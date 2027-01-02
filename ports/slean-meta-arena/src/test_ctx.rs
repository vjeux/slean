//! A checker for unit tests: a small `ArenaCtx` over an environment read from an export.

use super::*;
use crate::ctx::ReduceCtx;
use crate::{Config, Flags, MCtx, NameGen, ProjInfo};
use slean_base::number::Cut;
use slean_term::decl::ConstantInfo;
use slean_term::{BinderInfo, LevelsId, Local};

/// Minimal `ArenaCtx` test host over an in-memory lean4export environment.
pub(crate) struct TestCtx {
    mctx: MCtx,
    cfg: Config,
    /// Optional mock typeclass resolution answer for `synth_pending`.
    mock_inst: Option<ExprId>,
    /// How often the question's local context was read, which has the variables 0 to 2.
    pub(crate) contexts_read: usize,
}

impl ReduceCtx for TestCtx {
    type Object = (&'static str, u32);
    const MVARS: bool = true;
    const FOREIGN_FVARS: bool = false;
    const META_LEVELS: bool = true;

    fn rules(&self) -> crate::Rules {
        crate::Rules::default()
    }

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
    fn whnf_delayed_assigned(
        chk: &mut Checker<'_, Self>,
        f: ExprId,
        e: ExprId,
    ) -> R<Option<ExprId>> {
        crate::whnf_delayed_assigned(chk, f, e)
    }
    fn mvar_type(&mut self, _st: &mut Local<'_>, e: ExprId) -> Option<ExprId> {
        self.mctx.decl(e).map(|d| d.ty)
    }
}

impl ArenaCtx for TestCtx {
    fn mctx(&self) -> &MCtx {
        &self.mctx
    }
    fn mctx_mut(&mut self) -> &mut MCtx {
        &mut self.mctx
    }
    fn question_lctx(chk: &mut Checker<'_, Self>) -> crate::Lctx {
        chk.ctx.contexts_read += 1;
        crate::Lctx::new([0, 1, 2].into(), crate::Home::QUESTION)
    }
    fn config(&self) -> Config {
        self.cfg
    }
    fn with_config<'c, T>(
        chk: &mut Checker<'c, Self>,
        cfg: Config,
        f: impl FnOnce(&mut Checker<'c, Self>) -> T,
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
        c == chk.st.mk_name_from_dotted("Cls")
    }
    fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<Cut>> {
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
    fn aux_parent_projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<(Cut, bool)> {
        None
    }
    fn charge_heartbeats(&self, _n: u64) {}

    /// (Two maps have one content here if they have as many entries.)
    fn mdata_eq(chk: &Checker<'_, Self>, a: slean_term::MDataId, b: slean_term::MDataId) -> bool {
        chk.st.mdata(a).0.len() == chk.st.mdata(b).0.len()
    }
    fn mdata_hash(chk: &Checker<'_, Self>, m: slean_term::MDataId) -> Option<u64> {
        Some(chk.st.mdata(m).0.len() as u64)
    }

    fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
        Ok(())
    }
    fn synth_pending(chk: &mut Checker<'_, Self>, m: ExprId) -> R<bool> {
        if let Some(val) = chk.ctx.mock_inst {
            let ok = defeq::is_def_eq(chk, m, val)?;
            return Ok(ok);
        }
        Ok(false)
    }
}

/// `T : Type`, `U : Type`, `t : T`, `u : U`, `Cls : Type → Type`, `instT : Cls T`,
/// `myId : {α : Type} → α → α`, `useCls : {α : Type} → [Cls α] → α → α`.
const ELAB_EXPORT: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
    "\n",
    r#"{"in":2,"str":{"pre":0,"str":"U"}}"#,
    "\n",
    r#"{"in":3,"str":{"pre":0,"str":"t"}}"#,
    "\n",
    r#"{"in":4,"str":{"pre":0,"str":"u"}}"#,
    "\n",
    r#"{"in":5,"str":{"pre":0,"str":"myId"}}"#,
    "\n",
    r#"{"in":6,"str":{"pre":0,"str":"α"}}"#,
    "\n",
    r#"{"in":7,"str":{"pre":0,"str":"x"}}"#,
    "\n",
    r#"{"in":8,"str":{"pre":0,"str":"Cls"}}"#,
    "\n",
    r#"{"in":9,"str":{"pre":0,"str":"instT"}}"#,
    "\n",
    r#"{"in":10,"str":{"pre":0,"str":"useCls"}}"#,
    "\n",
    r#"{"in":11,"str":{"pre":0,"str":"inst"}}"#,
    "\n",
    r#"{"in":12,"str":{"pre":0,"str":"myEq"}}"#,
    "\n",
    r#"{"in":13,"str":{"pre":0,"str":"y"}}"#,
    "\n",
    r#"{"il":1,"succ":0}"#,
    "\n",
    r#"{"ie":0,"sort":1}"#,
    "\n",
    r#"{"ie":17,"sort":0}"#,
    "\n",
    r#"{"const":{"name":1,"us":[]},"ie":1}"#,
    "\n",
    r#"{"const":{"name":2,"us":[]},"ie":2}"#,
    "\n",
    r#"{"bvar":0,"ie":3}"#,
    "\n",
    r#"{"bvar":1,"ie":4}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":4,"name":7,"type":3},"ie":5}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"implicit","body":5,"name":6,"type":0},"ie":6}"#,
    "\n",
    r#"{"ie":7,"lam":{"binderInfo":"default","body":3,"name":7,"type":3}}"#,
    "\n",
    r#"{"ie":8,"lam":{"binderInfo":"implicit","body":7,"name":6,"type":0}}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":0,"name":6,"type":0},"ie":9}"#,
    "\n",
    r#"{"const":{"name":8,"us":[]},"ie":10}"#,
    "\n",
    r#"{"app":{"arg":1,"fn":10},"ie":11}"#,
    "\n",
    r#"{"app":{"arg":3,"fn":10},"ie":12}"#,
    "\n",
    r#"{"bvar":2,"ie":13}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":13,"name":7,"type":4},"ie":14}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"instImplicit","body":14,"name":11,"type":12},"ie":15}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"implicit","body":15,"name":6,"type":0},"ie":16}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":17,"name":13,"type":4},"ie":18}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":18,"name":7,"type":3},"ie":19}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"implicit","body":19,"name":6,"type":0},"ie":20}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":1}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":2}}"#,
    "\n",
    r#"{"def":{"all":[5],"hints":{"regular":1},"levelParams":[],"name":5,"safety":"safe","type":6,"value":8}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":8,"type":9}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":9,"type":11}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":10,"type":16}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":12,"type":20}}"#,
    "\n",
);

pub(crate) fn with_test_checker<R>(f: impl FnOnce(&mut Checker<'_, TestCtx>) -> R) -> R {
    let ex = slean_olean::ndjson::read_bytes(ELAB_EXPORT.as_bytes()).expect("read export");
    let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("build env");
    let ctx = TestCtx {
        mctx: MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []),
        cfg: Config {
            transparency: crate::Transparency::Default,
            beta: true,
            iota: true,
            zeta: true,
            zeta_have: true,
            zeta_delta: true,
            zeta_unused: true,
            proj: crate::ProjMode::Yes,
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
            string_lit_to_ctor: true,
            can_unfold_at_matcher: false,
            in_type_class_resolution: false.into(),
            univ_approx: true.into(),
            synth_pending_depth: 0.into(),
            max_synth_pending_depth: 1.into(),
        },
        mock_inst: None,
        contexts_read: 0,
    };
    let mut chk = Checker::with_ctx(&ex.store, &env, ctx);
    chk.ctx.mctx.ngen = NameGen {
        prefix: chk.st.mk_name_from_dotted("_uniq"),
        idx: 1u64.into(),
    };
    f(&mut chk)
}

/// spec 027 FR20: `whnf_delayed_assigned` expands a delayed-assigned metavariable applied to
/// enough arguments once its pending metavariable instantiates without expression
/// metavariables, and leaves under-applied or still-mvar-containing pending terms untouched.
#[test]
fn whnf_delayed_assigned_expands_when_pending_is_ground() {
    with_test_checker(|chk| {
        let a_nm = chk.st.mk_name_from_dotted("a");
        let b_nm = chk.st.mk_name_from_dotted("b");
        let m_nm = chk.st.mk_name_from_dotted("_uniq.101");
        let p_nm = chk.st.mk_name_from_dotted("_uniq.102");
        let x = chk.st.mk_fvar(slean_term::FVarId(7));
        let a = chk.st.mk_const(a_nm, LevelsId::EMPTY);
        let b = chk.st.mk_const(b_nm, LevelsId::EMPTY);
        let m = chk.st.mk_mvar(m_nm);
        let pending = chk.st.mk_mvar(p_nm);
        chk.ctx.mctx.add_delayed(
            m,
            crate::DelayedAssign {
                fvars: vec![x],
                pending,
            },
        );
        let body = chk.st.mk_pi(NameId::ANONYMOUS, x, b, BinderInfo::Default);
        let app = chk.st.mk_app(m, a);
        // Before `pending` is assigned, `whnf_core(m a)` does not expand or decline.
        assert_eq!(chk.whnf_core(app).unwrap(), app);
        // After `pending := x → b` (ground in expr mvars), `whnf_core(m a)` reduces to `a → b`.
        chk.ctx.mctx.assign(pending, body);
        let expected = chk.st.mk_pi(NameId::ANONYMOUS, a, b, BinderInfo::Default);
        assert_eq!(chk.whnf_core(app).unwrap(), expected);
        // Under-applied `m` (0 args < 1 fvar) does not expand.
        assert_eq!(chk.whnf_core(m).unwrap(), m);
    });
}
