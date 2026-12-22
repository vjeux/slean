//! Dot notation in the native elaborator (spec 027 FR29): slean-meta-arena's `elab_lval` over a
//! host whose environment lookups (`ArenaCtx::lval_target`) name a structure's field and a
//! method of its namespace.

use slean_kernel::R;
use slean_meta_arena::ctx::ReduceCtx;
use slean_meta_arena::elab::{ElabTerm, InfoKind, elab_term};
use slean_meta_arena::elab_lval::{LValKey, LValLookup, LValSel, LValTarget};
use slean_meta_arena::{
    ArenaCtx, Checker, Config, Flags, MCtx, NameGen, ProjInfo, ProjMode, Transparency, defeq, infer,
};
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, LevelsId, Local, NameId, Terms as _, TermsMut as _};

/// `T S : Type`, `S.x : (self : S) → T`, `S.double : (t : T) → (s : S) → T`, `s : S`, `t : T`.
const EXPORT: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
    "\n",
    r#"{"in":2,"str":{"pre":0,"str":"S"}}"#,
    "\n",
    r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
    "\n",
    r#"{"in":4,"str":{"pre":2,"str":"double"}}"#,
    "\n",
    r#"{"in":5,"str":{"pre":0,"str":"s"}}"#,
    "\n",
    r#"{"in":6,"str":{"pre":0,"str":"t"}}"#,
    "\n",
    r#"{"in":7,"str":{"pre":0,"str":"self"}}"#,
    "\n",
    r#"{"il":1,"succ":0}"#,
    "\n",
    r#"{"ie":0,"sort":1}"#,
    "\n",
    r#"{"const":{"name":1,"us":[]},"ie":1}"#,
    "\n",
    r#"{"const":{"name":2,"us":[]},"ie":2}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":1,"name":7,"type":2},"ie":3}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":1,"name":5,"type":2},"ie":4}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":4,"name":6,"type":1},"ie":5}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":3}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":5}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":2}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":1}}"#,
    "\n",
);

/// A host over the export: `S`'s field `x` is `S.x`, its method `double` is `S.double`.
struct Host {
    mctx: MCtx,
    cfg: Config,
    local_insts: Vec<(NameId, ExprId)>,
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
    fn is_class(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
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
    fn lval_target(chk: &mut Checker<'_, Self>, s: Option<NameId>, key: LValKey) -> LValLookup {
        let struct_s = chk.st.mk_name_from_dotted("S");
        let (x, double) = (
            chk.st.mk_name_from_dotted("x"),
            chk.st.mk_name_from_dotted("double"),
        );
        match (s, key) {
            (Some(s), LValKey::Field(f)) if s == struct_s && f == x => {
                LValLookup::Found(LValTarget::ProjFn {
                    path: Vec::new(),
                    proj_fn: chk.st.mk_name_from_dotted("S.x"),
                    num_params: 0,
                })
            }
            (Some(s), LValKey::Field(f)) if s == struct_s && f == double => {
                LValLookup::Found(LValTarget::Method {
                    name: chk.st.mk_name_from_dotted("S.double"),
                    base: struct_s,
                })
            }
            _ => LValLookup::NotFound,
        }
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

fn field(chk: &mut Checker<'_, Host>, name: &str, info_idx: u32) -> LValSel {
    LValSel::Field {
        name: chk.st.mk_name_from_dotted(name),
        levels: None,
        info_idx,
        ref_idx: info_idx + 10,
    }
}

/// spec 027 FR29: `s.x` is the projection applied to `s` (`(self := s)` as its first explicit
/// argument), with info for the head (at the expected type), the access, the field and the term.
#[test]
fn a_structure_field_access_applies_its_projection() {
    with_host(|chk| {
        let s = chk.st.mk_name_from_dotted("s");
        let term = ElabTerm::LVals {
            univ_checkpoint: false,
            base: Box::new(ElabTerm::Const {
                name: s,
                levels: None,
                info_idx: 0,
            }),
            lvals: vec![field(chk, "x", 1)],
            args: Vec::new(),
            info_idx: 2,
        };
        let t = konst(chk, "T");
        let out = elab_term(chk, &term, Some(t), true).expect("elaborates");
        let (proj, s_c) = (konst(chk, "S.x"), konst(chk, "s"));
        assert_eq!(out.expr, chk.st.mk_app(proj, s_c));
        let slots: Vec<(InfoKind, u32, ExprId, Option<ExprId>)> = out
            .infos
            .iter()
            .map(|r| (r.kind, r.info_idx, r.expr, r.expected_ty))
            .collect();
        // Pre-order: the term's node around the head's, the access's completion at the field
        // (`addDotCompletionInfo`) and the projection's (spec 027 FR37).
        assert_eq!(
            slots,
            vec![
                (InfoKind::Term, 2, out.expr, Some(t)),
                (InfoKind::Head, 0, s_c, Some(t)),
                (InfoKind::DotCompletion, 11, s_c, Some(t)),
                (InfoKind::Term, 1, proj, None),
            ]
        );
    });
}

/// spec 027 FR29: `s.double t` puts `s` at `S.double`'s first parameter of type `S`, after the
/// explicit argument before it (`addLValArg`): `S.double t s`.
#[test]
fn a_method_access_puts_the_value_at_its_first_parameter_of_the_type() {
    with_host(|chk| {
        let (s, t) = (
            chk.st.mk_name_from_dotted("s"),
            chk.st.mk_name_from_dotted("t"),
        );
        let term = ElabTerm::LVals {
            univ_checkpoint: true,
            base: Box::new(ElabTerm::Const {
                name: s,
                levels: None,
                info_idx: 0,
            }),
            lvals: vec![field(chk, "double", 1)],
            args: vec![ElabTerm::Const {
                name: t,
                levels: None,
                info_idx: 3,
            }],
            info_idx: 2,
        };
        let t_ty = konst(chk, "T");
        let out = elab_term(chk, &term, Some(t_ty), true).expect("elaborates");
        let (double, s_c, t_c) = (konst(chk, "S.double"), konst(chk, "s"), konst(chk, "t"));
        assert_eq!(out.expr, chk.st.mk_apps(double, &[t_c, s_c]));
        let ty = infer::infer_type(chk, out.expr).expect("infers");
        assert!(defeq::is_def_eq(chk, ty, t_ty).expect("defeq"));
        // `addLValArg`'s telescope is discarded: no metavariable is left from it.
        assert!(!chk.st.expr(out.expr).has_mvar());
    });
}

/// spec 027 FR29: an access that does not resolve declines (the full elaborator reports it), and
/// leaves the metavariable context as it was.
#[test]
fn an_access_that_does_not_resolve_declines() {
    with_host(|chk| {
        let s = chk.st.mk_name_from_dotted("s");
        let term = ElabTerm::LVals {
            univ_checkpoint: false,
            base: Box::new(ElabTerm::Const {
                name: s,
                levels: None,
                info_idx: 0,
            }),
            lvals: vec![field(chk, "nope", 1)],
            args: Vec::new(),
            info_idx: 2,
        };
        let before = chk.ctx.mctx().created_mark();
        assert!(elab_term(chk, &term, None, true).is_err());
        assert_eq!(chk.ctx.mctx().created_mark(), before);
        let s_c = konst(chk, "s");
        assert!(matches!(chk.st.expr_view(s_c), ExprView::Const(..)));
    });
}
