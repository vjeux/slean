//! Numeric literals in the native elaborator (spec 027 FR28): slean-meta-arena's `elab_nat_lit`.

use slean_kernel::R;
use slean_meta_arena::ctx::ReduceCtx;
use slean_meta_arena::elab::{ElabTerm, NO_INFO, elab_term};
use slean_meta_arena::elab_lval::{LValKey, LValLookup};
use slean_meta_arena::{
    ArenaCtx, Checker, Config, Flags, MCtx, NameGen, ProjInfo, ProjMode, Transparency,
};
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, Local, NameId, TermsMut as _};

/// `OfNat OfNat.ofNat : Type` (only their presence matters), `T.{u, v} : Type (max u v)`,
/// `U.{u} : Type u`.
const EXPORT: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"OfNat"}}"#,
    "\n",
    r#"{"in":2,"str":{"pre":1,"str":"ofNat"}}"#,
    "\n",
    r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
    "\n",
    r#"{"in":4,"str":{"pre":0,"str":"U"}}"#,
    "\n",
    r#"{"in":5,"str":{"pre":0,"str":"u"}}"#,
    "\n",
    r#"{"in":6,"str":{"pre":0,"str":"v"}}"#,
    "\n",
    r#"{"il":1,"param":5}"#,
    "\n",
    r#"{"il":2,"param":6}"#,
    "\n",
    r#"{"il":3,"max":[1,2]}"#,
    "\n",
    r#"{"il":4,"succ":3}"#,
    "\n",
    r#"{"il":5,"succ":1}"#,
    "\n",
    r#"{"il":6,"succ":0}"#,
    "\n",
    r#"{"ie":0,"sort":4}"#,
    "\n",
    r#"{"ie":1,"sort":5}"#,
    "\n",
    r#"{"ie":2,"sort":6}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":2}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[5,6],"name":3,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[5],"name":4,"type":1}}"#,
    "\n",
);

/// A host over the export.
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
    fn float_of_scientific(_m: &slean_term::BigUint, _s: bool, _e: &slean_term::BigUint) -> f64 {
        unreachable!("no float literal here")
    }
    fn float32_of_scientific(_m: &slean_term::BigUint, _s: bool, _e: &slean_term::BigUint) -> f32 {
        unreachable!("no float literal here")
    }
    fn charge_heartbeats(&self, _n: u64) {}
    fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
        Ok(())
    }
    fn lval_target(_chk: &mut Checker<'_, Self>, _s: Option<NameId>, _key: LValKey) -> LValLookup {
        LValLookup::NotFound
    }
    fn exponent_threshold(_chk: &mut Checker<'_, Self>) -> u64 {
        5_000_000_000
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
            string_lit_to_ctor: true,
            config_univ_approx: true,
            in_type_class_resolution: false,
            univ_approx: true,
            synth_pending_depth: 0,
            max_synth_pending_depth: 1,
        },
    };
    let mut chk = Checker::with_ctx_on(st, &env, host, None);
    f(&mut chk)
}

/// The constant `c` at the universe parameters `ps`.
fn konst(chk: &mut Checker<'_, Host>, c: &str, ps: &[&str]) -> ExprId {
    let n = chk.st.mk_name_from_dotted(c);
    let ls: Vec<_> = ps
        .iter()
        .map(|p| {
            let p = chk.st.mk_name_from_dotted(p);
            chk.st.mk_param(p)
        })
        .collect();
    let ls = chk.st.intern_levels(&ls);
    chk.st.mk_const(n, ls)
}

/// spec 027 FR28: a literal whose type lives in a universe `max` stays on Lean's path. Lean
/// reads its level off a fresh type metavariable unified with the expected type, which
/// normalizes the `max` (`OfNat.ofNat.{max v u}` in a Mathlib `Type (max v u)`), and the native
/// elaborator does not reproduce that unification (positive control: a literal of a type in
/// `Type u` gets past the check).
#[test]
fn a_literal_whose_type_lives_in_a_universe_max_declines() {
    with_host(|chk| {
        let lit = ElabTerm::NatLit {
            val: 1,
            info_idx: NO_INFO,
        };
        let t = konst(chk, "T", &["u", "v"]);
        let err = elab_term(chk, &lit, Some(t), false).expect_err("declines");
        assert!(err.msg.contains("universe `max`"), "{}", err.msg);
        let u = konst(chk, "U", &["u"]);
        if let Err(e) = elab_term(chk, &lit, Some(u), false) {
            assert!(!e.msg.contains("universe `max`"), "{}", e.msg);
        }
    });
}

/// spec 027 FR20: `reduce_nat` evaluates `Nat.shiftLeft 0 (2^32)` to `0` and `Nat.shiftLeft 1
/// (1 << 25)` to `2^(2^25)` instead of falling back to recursive unfolding, and leaves
/// `Nat.shiftLeft 1 (2^32)` and `Nat.pow 2 (2^32)` (even under a raised threshold) unreduced
/// without hanging or OOMing.
#[test]
fn reduce_nat_shift_left_zero_and_pow_bounds() {
    use slean_term::{ExprView, Terms as _};

    with_host(|chk| {
        let shl = konst(chk, "Nat.shiftLeft", &[]);
        let pow = konst(chk, "Nat.pow", &[]);
        let z0 = chk.st.mk_nat_small(0);
        let one = chk.st.mk_nat_small(1);
        let two = chk.st.mk_nat_small(2);
        let big_exp = chk.st.mk_nat_small(1u64 << 32);
        let mid_exp = chk.st.mk_nat_small(1u64 << 25);

        // `0 <<< (2^32)` reduces to `0`.
        let e_shl0 = chk.st.mk_apps(shl, &[z0, big_exp]);
        assert_eq!(
            slean_meta_arena::offset::reduce_nat(chk, e_shl0).unwrap(),
            Some(z0)
        );

        // `1 <<< (1 << 25)` reduces to a literal (4 MiB).
        let e_shl_mid = chk.st.mk_apps(shl, &[one, mid_exp]);
        let r_mid = slean_meta_arena::offset::reduce_nat(chk, e_shl_mid)
            .unwrap()
            .expect("1 <<< (1 << 25) reduces");
        assert!(matches!(chk.st.expr_view(r_mid), ExprView::NatBig(_)));

        // `1 <<< (2^32)` refuses immediately with an error (preventing recursive unfolding hang
        // when `maxRecDepth` is raised), while `2 ^ (2^32)` leaves unreduced cleanly.
        let e_shl_huge = chk.st.mk_apps(shl, &[one, big_exp]);
        assert!(slean_meta_arena::offset::reduce_nat(chk, e_shl_huge).is_err());
        let e_pow_huge = chk.st.mk_apps(pow, &[two, big_exp]);
        assert_eq!(
            slean_meta_arena::offset::reduce_nat(chk, e_pow_huge).unwrap(),
            None
        );

        // `2 ^ 10` reduces accurately via binary exponentiation.
        let ten = chk.st.mk_nat_small(10);
        let e_pow10 = chk.st.mk_apps(pow, &[two, ten]);
        let expected_1024 = chk.st.mk_nat_small(1024);
        assert_eq!(
            slean_meta_arena::offset::reduce_nat(chk, e_pow10).unwrap(),
            Some(expected_1024)
        );
    });
}
