//! Binders in the native elaborator (spec 027 FR30, FR31): slean-meta-arena's `elab_binders` on
//! `fun (x : T) => f x`, `fun x => f x` and `(x : T) → T`, over `T : Type`, `f : T → T`.

use slean_kernel::R;
use slean_meta_arena::ctx::ReduceCtx;
use slean_meta_arena::elab::{ElabTerm, InfoKind, NO_SCOPE, elab_term};
use slean_meta_arena::elab_binders::FunBinder;
use slean_meta_arena::{
    ArenaCtx, Checker, Config, Flags, MCtx, NameGen, ProjInfo, ProjMode, Transparency,
};
use slean_term::decl::ConstantInfo;
use slean_term::{
    BinderInfo, ExprId, ExprView, LevelsId, Local, NameId, Terms as _, TermsMut as _,
};

/// `T : Type`, `f : (x : T) → T`.
const EXPORT: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
    "\n",
    r#"{"in":2,"str":{"pre":0,"str":"f"}}"#,
    "\n",
    r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
    "\n",
    r#"{"il":1,"succ":0}"#,
    "\n",
    r#"{"ie":0,"sort":1}"#,
    "\n",
    r#"{"const":{"name":1,"us":[]},"ie":1}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":1,"name":3,"type":1},"ie":2}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":2}}"#,
    "\n",
);

struct Host {
    mctx: MCtx,
    cfg: Config,
    local_insts: Vec<(NameId, ExprId)>,
    classes: Vec<NameId>,
}

impl ReduceCtx for Host {
    const MVARS: bool = true;
    const FOREIGN_FVARS: bool = false;
    const KERNEL_RECURSORS: bool = true;
    const META_LEVELS: bool = true;

    fn unfold_ok(&self, _st: &Local<'_>, _c: &ConstantInfo) -> bool {
        true
    }
    fn zeta(&self) -> bool {
        true
    }
    fn zeta_delta(&self) -> bool {
        true
    }
    fn mvar_value(&mut self, _st: &mut Local<'_>, e: ExprId) -> Option<ExprId> {
        self.mctx.value(e)
    }
    fn mvar_type(&mut self, _st: &mut Local<'_>, e: ExprId) -> Option<ExprId> {
        self.mctx.decl(e).map(|d| d.ty)
    }
}

impl ArenaCtx for Host {
    fn mctx(&self) -> &MCtx {
        &self.mctx
    }
    fn mctx_mut(&mut self) -> &mut MCtx {
        &mut self.mctx
    }
    fn local_instances<'c>(chk: &'c mut Checker<'_, Self>) -> &'c mut Vec<(NameId, ExprId)> {
        &mut chk.ctx.local_insts
    }
    fn config(&self) -> Config {
        self.cfg
    }
    fn with_config<T>(
        chk: &mut Checker<'_, Self>,
        cfg: Config,
        f: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T {
        let old = chk.ctx.cfg;
        chk.ctx.cfg = cfg;
        let r = f(chk);
        chk.ctx.cfg = old;
        r
    }
    fn flags(&self) -> Flags {
        Flags::default()
    }
    fn is_reducible(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<ProjInfo> {
        None
    }
    fn is_class(chk: &mut Checker<'_, Self>, c: NameId) -> bool {
        chk.ctx.classes.contains(&c)
    }
    fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<u32>> {
        None
    }
    fn is_matcher(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn unfold_proj_inst(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
        Ok(None)
    }
    fn unification_hint_candidates(_chk: &mut Checker<'_, Self>, _t: ExprId) -> R<Vec<NameId>> {
        Ok(Vec::new())
    }
    fn is_pattern_annotation(_chk: &mut Checker<'_, Self>, _m: slean_term::MDataId) -> bool {
        false
    }
    fn is_nondep_let(_chk: &mut Checker<'_, Self>, _x: ExprId) -> bool {
        false
    }
    fn let_decls_between(_chk: &mut Checker<'_, Self>, _a: ExprId, _b: ExprId) -> bool {
        false
    }
    fn structure_field_projection(
        _chk: &mut Checker<'_, Self>,
        _induct: NameId,
        _i: u32,
    ) -> Option<NameId> {
        None
    }
    fn aux_parent_projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<(u32, bool)> {
        None
    }
    fn charge_heartbeats(&self, _n: u64) {}
    fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
        Ok(())
    }
}

fn with_host<T>(f: impl FnOnce(&mut Checker<'_, Host>) -> T) -> T {
    let ex = slean_olean::ndjson::read_bytes(EXPORT.as_bytes(), 1).expect("read the export");
    let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
    let mut st = ex.store.local();
    let prefix = st.mk_name_from_dotted("_uniq");
    let mut mctx = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
    mctx.ngen = NameGen { prefix, idx: 1 };
    let host = Host {
        mctx,
        local_insts: Vec::new(),
        classes: Vec::new(),
        cfg: Config {
            transparency: Transparency::Default,
            beta: true,
            iota: true,
            zeta: true,
            zeta_have: true,
            zeta_delta: true,
            zeta_unused: true,
            proj: ProjMode::Yes,
            eta_struct: 0,
            proof_irrelevance: true,
            assign_synthetic_opaque: false,
            fo_approx: false,
            ctx_approx: false,
            const_approx: false,
            quasi_pattern_approx: false,
            is_def_eq_stuck_ex: false,
            unification_hints: false,
            offset_cnstrs: true,
            config_univ_approx: true,
            can_unfold_at_matcher: false,
            string_lit_to_ctor: true,
            in_type_class_resolution: false,
            univ_approx: true,
            synth_pending_depth: 0,
            max_synth_pending_depth: 1,
        },
    };
    let mut chk = Checker::with_ctx_on(st, &env, host, None);
    f(&mut chk)
}

fn konst(chk: &mut Checker<'_, Host>, dotted: &str) -> ExprId {
    let n = chk.st.mk_name_from_dotted(dotted);
    chk.st.mk_const(n, LevelsId::EMPTY)
}

/// `fun <binder> => f x`, the binder `x` at slot 0 with the type `ty`, `x` at 1, `f x` at 2,
/// the term at 3.
fn fun_f_x(chk: &mut Checker<'_, Host>, ty: ElabTerm) -> ElabTerm {
    let (x, f) = (
        chk.st.mk_name_from_dotted("x"),
        chk.st.mk_name_from_dotted("f"),
    );
    ElabTerm::Fun {
        binders: vec![FunBinder {
            name: x,
            ty: Box::new(ty),
            bi: BinderInfo::Default,
            ref_idx: 0,
        }],
        body: Box::new(ElabTerm::App {
            f: Box::new(ElabTerm::Const {
                name: f,
                levels: None,
                info_idx: 4,
            }),
            args: vec![ElabTerm::Bound {
                idx: 0,
                info_idx: 1,
            }],
            explicit: false,
            info_idx: 2,
        }),
        info_idx: 3,
    }
}

/// The lambda `fun x : T => f x`.
fn lam_f_x(chk: &mut Checker<'_, Host>) -> ExprId {
    let (t, f) = (konst(chk, "T"), konst(chk, "f"));
    let x = chk.st.mk_name_from_dotted("x");
    let b0 = chk.st.mk_bvar(0);
    let body = chk.st.mk_app(f, b0);
    chk.st.mk_lam(x, t, body, BinderInfo::Default)
}

/// spec 027 FR30: `fun (x : T) => f x` is the lambda; its binder is a local of the session whose
/// name is the generator's next (`mkFreshFVarId`), its `TermInfo` a binder's in its own scope,
/// the body's `TermInfo`s in that scope, the term's (their parent) outside.
#[test]
fn a_fun_with_a_typed_binder_elaborates_under_its_local() {
    with_host(|chk| {
        let t = ElabTerm::Const {
            name: chk.st.mk_name_from_dotted("T"),
            levels: None,
            info_idx: 5,
        };
        let term = fun_f_x(chk, t);
        let (t_c, f_c) = (konst(chk, "T"), konst(chk, "f"));
        let expected = {
            let x = chk.st.mk_name_from_dotted("x");
            chk.st.mk_pi(x, t_c, t_c, BinderInfo::Default)
        };
        // `elabType`'s universe metavariable takes the generator's first name, the binder the
        // next.
        let next = chk.ctx.mctx().ngen.idx;
        let out = elab_term(chk, &term, Some(expected), true).expect("elaborates");
        assert_eq!(out.expr, lam_f_x(chk));
        assert_eq!(out.locals.len(), 1);
        assert_eq!(out.locals[0].name_idx, next + 1);
        assert_eq!(out.locals[0].parent, NO_SCOPE);
        let x = out.locals[0].fvar;
        let fx = chk.st.mk_app(f_c, x);
        // Pre-order, each with its parent record: the term's, then under it its binder's type,
        // the binder's own and the body's (the application's head and argument under it).
        let infos: Vec<(u32, u32, ExprId, u32, bool)> = out
            .infos
            .iter()
            .map(|r| {
                (
                    r.info_idx,
                    r.parent,
                    r.expr,
                    r.scope,
                    r.kind == InfoKind::Binder,
                )
            })
            .collect();
        let root = u32::MAX;
        assert_eq!(
            infos,
            vec![
                (3, root, out.expr, NO_SCOPE, false),
                // An identifier elaborated as a term: `elabIdent`'s node around `elabAppFnId`'s
                // (spec 027 FR37); a head, `elabAppFnId`'s alone.
                (5, 0, t_c, NO_SCOPE, false),
                (5, 1, t_c, NO_SCOPE, false),
                (0, 0, x, 0, true),
                (2, 0, fx, 0, false),
                (4, 4, f_c, 0, false),
                (1, 4, x, 0, false),
                (1, 6, x, 0, false),
            ]
        );
    });
}

/// spec 027 FR30: `fun x => f x` against `T → T`: the binder's type, a hole, is the expected
/// type's domain (`propagateExpectedType`).
#[test]
fn a_fun_binder_without_a_type_takes_the_expected_domain() {
    with_host(|chk| {
        let term = fun_f_x(chk, ElabTerm::Hole { info_idx: 5 });
        let t_c = konst(chk, "T");
        let expected = {
            let x = chk.st.mk_name_from_dotted("x");
            chk.st.mk_pi(x, t_c, t_c, BinderInfo::Default)
        };
        let out = elab_term(chk, &term, Some(expected), true).expect("elaborates");
        assert_eq!(out.expr, lam_f_x(chk));
    });
}

/// spec 027 FR30: `fun x => x` with nothing to infer the binder's type from declines (Lean
/// reports it through the binder's error context) and leaves the metavariable context as it was.
#[test]
fn a_fun_binder_whose_type_is_not_inferred_declines() {
    with_host(|chk| {
        let x = chk.st.mk_name_from_dotted("x");
        let term = ElabTerm::Fun {
            binders: vec![FunBinder {
                name: x,
                ty: Box::new(ElabTerm::Hole { info_idx: 5 }),
                bi: BinderInfo::Default,
                ref_idx: 0,
            }],
            body: Box::new(ElabTerm::Bound {
                idx: 0,
                info_idx: 1,
            }),
            info_idx: 3,
        };
        let before = chk.ctx.mctx().created_mark();
        assert!(elab_term(chk, &term, None, true).is_err());
        assert_eq!(chk.ctx.mctx().created_mark(), before);
        let t_c = konst(chk, "T");
        assert!(matches!(chk.st.expr_view(t_c), ExprView::Const(..)));
    });
}

/// spec 027 FR31: `(x : T) → T` (and `∀ (x : T), T`) is the `forall` over the binder's local,
/// its body elaborated as a type under it; the binder's `TermInfo` a binder's in its scope.
#[test]
fn a_forall_elaborates_its_body_as_a_type_under_its_local() {
    with_host(|chk| {
        let (x, t) = (
            chk.st.mk_name_from_dotted("x"),
            chk.st.mk_name_from_dotted("T"),
        );
        let term = ElabTerm::Forall {
            binders: vec![FunBinder {
                name: x,
                ty: Box::new(ElabTerm::Const {
                    name: t,
                    levels: None,
                    info_idx: 5,
                }),
                bi: BinderInfo::Default,
                ref_idx: 0,
            }],
            body: Box::new(ElabTerm::Const {
                name: t,
                levels: None,
                info_idx: 1,
            }),
            info_idx: 3,
        };
        let out = elab_term(chk, &term, None, true).expect("elaborates");
        let t_c = konst(chk, "T");
        assert_eq!(out.expr, chk.st.mk_pi(x, t_c, t_c, BinderInfo::Default));
        assert_eq!(out.locals.len(), 1);
        let xv = out.locals[0].fvar;
        let infos: Vec<(u32, u32, ExprId, u32, bool)> = out
            .infos
            .iter()
            .map(|r| {
                (
                    r.info_idx,
                    r.parent,
                    r.expr,
                    r.scope,
                    r.kind == InfoKind::Binder,
                )
            })
            .collect();
        assert_eq!(
            infos,
            vec![
                (3, u32::MAX, out.expr, NO_SCOPE, false),
                // Each identifier: `elabIdent`'s node around `elabAppFnId`'s (spec 027 FR37).
                (5, 0, t_c, NO_SCOPE, false),
                (5, 1, t_c, NO_SCOPE, false),
                (0, 0, xv, 0, true),
                (1, 0, t_c, 0, false),
                (1, 4, t_c, 0, false),
            ]
        );
    });
}

/// spec 027 FR33: `let x := f; x` infers `x`'s type (`T → U`) from `f`, records
/// `ElabLocal.value = Some((f, false))`, records the binder's `TermInfo` in its scope, and emits a
/// dependent `letE`.
#[test]
fn a_let_elaborates_value_and_body_under_its_local() {
    with_host(|chk| {
        let (x, f_nm) = (
            chk.st.mk_name_from_dotted("x"),
            chk.st.mk_name_from_dotted("f"),
        );
        let term = ElabTerm::Let {
            name: x,
            ty: Box::new(ElabTerm::Hole { info_idx: 5 }),
            val: Box::new(ElabTerm::Const {
                name: f_nm,
                levels: None,
                info_idx: 6,
            }),
            body: Box::new(ElabTerm::Bound {
                idx: 0,
                info_idx: 1,
            }),
            nondep: false,
            ref_idx: 0,
            ty_idx: slean_meta_arena::elab::NO_INFO,
            info_idx: 3,
        };
        let (t_c, f_c) = (konst(chk, "T"), konst(chk, "f"));
        let arrow = chk
            .st
            .mk_pi(NameId::ANONYMOUS, t_c, t_c, BinderInfo::Default);
        let out = elab_term(chk, &term, Some(arrow), true).expect("let elaborates");
        let b0 = chk.st.mk_bvar(0);
        let ExprView::Let(nm, ty, val, body, nondep) = chk.st.expr_view(out.expr) else {
            panic!("expected Let expression");
        };
        assert_eq!((nm, val, body, nondep), (x, f_c, b0, false));
        assert!(slean_meta_arena::defeq::is_def_eq(chk, ty, arrow).unwrap());
        assert_eq!(out.locals.len(), 1);
        assert_eq!(out.locals[0].value, Some((f_c, false)));
        let xv = out.locals[0].fvar;
        let infos: Vec<(u32, u32, ExprId, u32, bool)> = out
            .infos
            .iter()
            .map(|r| {
                (
                    r.info_idx,
                    r.parent,
                    slean_meta_arena::inst(chk, r.expr),
                    r.scope,
                    r.kind == InfoKind::Binder,
                )
            })
            .collect();
        assert_eq!(
            infos,
            vec![
                (3, u32::MAX, out.expr, NO_SCOPE, false),
                (5, 0, ty, NO_SCOPE, false),
                // Each identifier: `elabIdent`'s node around `elabAppFnId`'s (spec 027 FR37).
                (6, 0, f_c, NO_SCOPE, false),
                (6, 2, f_c, NO_SCOPE, false),
                (0, 0, xv, 0, true),
                (1, 0, xv, 0, false),
                (1, 5, xv, 0, false),
            ]
        );
    });
}

/// spec 027 FR33: `have h : T → T := f; h` keeps its binding nondependent (`nondep = true`) in
/// both the emitted `letE` and `ElabLocal.value`, without zeta-unfolding `h` in the body.
#[test]
fn a_have_keeps_its_binding_nondependent_and_opaque() {
    with_host(|chk| {
        let (h, t_nm, f_nm) = (
            chk.st.mk_name_from_dotted("h"),
            chk.st.mk_name_from_dotted("T"),
            chk.st.mk_name_from_dotted("f"),
        );
        let term = ElabTerm::Let {
            name: h,
            ty: Box::new(ElabTerm::Arrow {
                domain: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: slean_meta_arena::elab::NO_INFO,
                }),
                body: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: slean_meta_arena::elab::NO_INFO,
                }),
                info_idx: 5,
            }),
            val: Box::new(ElabTerm::Const {
                name: f_nm,
                levels: None,
                info_idx: 6,
            }),
            body: Box::new(ElabTerm::Bound {
                idx: 0,
                info_idx: 1,
            }),
            nondep: true,
            ref_idx: 0,
            ty_idx: slean_meta_arena::elab::NO_INFO,
            info_idx: 3,
        };
        let (t_c, f_c) = (konst(chk, "T"), konst(chk, "f"));
        let arrow = chk
            .st
            .mk_pi(NameId::ANONYMOUS, t_c, t_c, BinderInfo::Default);
        let out = elab_term(chk, &term, Some(arrow), true).expect("have elaborates");
        let b0 = chk.st.mk_bvar(0);
        let ExprView::Let(nm, _ty, val, body, nondep) = chk.st.expr_view(out.expr) else {
            panic!("expected Let expression");
        };
        assert_eq!((nm, val, body, nondep), (h, f_c, b0, true));
        assert_eq!(out.locals.len(), 1);
        assert_eq!(out.locals[0].value, Some((f_c, true)));
        // A `have` local is opaque (no value in the checker's local context), so `whnf` never
        // zeta-unfolds it.
        assert!(chk.local_decl(out.locals[0].fvar).unwrap().value.is_none());
    });
}

/// spec 027 FR33: a `let` whose type still holds a metavariable after elaborating its value and
/// body declines cleanly without leaking created metavariables.
#[test]
fn a_let_with_uninferred_type_declines() {
    with_host(|chk| {
        let x = chk.st.mk_name_from_dotted("x");
        let term = ElabTerm::Let {
            name: x,
            ty: Box::new(ElabTerm::Hole { info_idx: 5 }),
            val: Box::new(ElabTerm::Hole { info_idx: 6 }),
            body: Box::new(ElabTerm::Bound {
                idx: 0,
                info_idx: 1,
            }),
            nondep: false,
            ref_idx: 0,
            ty_idx: slean_meta_arena::elab::NO_INFO,
            info_idx: 3,
        };
        let before = chk.ctx.mctx().created_mark();
        assert!(elab_term(chk, &term, None, true).is_err());
        assert_eq!(chk.ctx.mctx().created_mark(), before);
    });
}

/// spec 027 FR33: a `let`/`have` whose binder type is a class declines cleanly so Lean's
/// elaborator registers it as a local instance in the body (matching `elab_fun` and `elab_forall`).
#[test]
fn a_let_with_class_type_declines() {
    with_host(|chk| {
        let t_nm = chk.st.mk_name_from_dotted("T");
        chk.ctx.classes.push(t_nm);
        let x = chk.st.mk_name_from_dotted("inst");
        let term = ElabTerm::Let {
            name: x,
            ty: Box::new(ElabTerm::Arrow {
                domain: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: slean_meta_arena::elab::NO_INFO,
                }),
                body: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: slean_meta_arena::elab::NO_INFO,
                }),
                info_idx: 2,
            }),
            val: Box::new(ElabTerm::Const {
                name: chk.st.mk_name_from_dotted("f"),
                levels: None,
                info_idx: 3,
            }),
            body: Box::new(ElabTerm::Bound {
                idx: 0,
                info_idx: 4,
            }),
            nondep: false,
            ref_idx: 0,
            ty_idx: slean_meta_arena::elab::NO_INFO,
            info_idx: 1,
        };
        let before = chk.ctx.mctx().created_mark();
        let err = elab_term(chk, &term, None, true).expect_err("class-typed let must decline");
        assert!(err.msg.contains("class"), "unexpected error: {}", err.msg);
        assert_eq!(chk.ctx.mctx().created_mark(), before);
    });
}
