//! The compiled lambdas of hand-written instances in Lean v4.37.0's `src/Lean/Meta/
//! AbstractMVars.lean`, `SynthInstance.lean`, `Instances.lean` and `Basic.lean` (Copyright
//! Microsoft Corporation, Apache 2.0). Their instance objects are FR46 generated constants (paps
//! of these lambdas), so the all-Rust link needs the lambdas themselves (spec 016).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::OptionApi as _;
use lean_types::ProdApi as _;

/// `getMCtx := return (← get).mctx` at a `StateM` whose state holds the context in field
/// `idx`: `(s.mctx, s)`, the state given twice (borrowed, then owned) as the compiled code does.
fn get_mctx(s: &Obj, s_owned: Obj, idx: usize) -> Obj {
    let mctx = s.ctor().expect("a state structure").field(idx).clone();
    lean_types::Prod::<Obj, Obj>::new(mctx, s_owned).into_obj()
}

/// `modifyMCtx f := modify fun s => { s with mctx := f s.mctx }`: `((), s')`, the field moved
/// out of an exclusive state, updated and put back (a shared one is copied first).
fn modify_mctx(f: Obj, s: Obj, idx: usize) -> Obj {
    let mut s = s;
    {
        let mut c = s.make_mut().expect("a state structure");
        let m = c.take(idx);
        c.set(idx, Closure::from_obj(f).apply1(m));
    }
    lean_types::Prod::<Obj, Obj>::new(Obj::boxed(0), s).into_obj()
}

/// `AbstractMVars.instMonadMCtxM._lam_0` (AbstractMVars.lean:32): `getMCtx`, `mctx` being
/// `State`'s field 2.
#[lean_obj::lean_export("Lean.Meta.AbstractMVars.instMonadMCtxM._lam_0", boxed)]
pub fn abstract_mvars_get_mctx(s: &Obj, s_owned: Obj) -> Obj {
    get_mctx(s, s_owned, 2)
}

/// `AbstractMVars.instMonadMCtxM._lam_1` (AbstractMVars.lean:33): `modifyMCtx`.
#[lean_obj::lean_export("Lean.Meta.AbstractMVars.instMonadMCtxM._lam_1")]
pub fn abstract_mvars_modify_mctx(f: Obj, s: Obj) -> Obj {
    modify_mctx(f, s, 2)
}

/// `SynthInstance.MkTableKey.instMonadMCtxM._lam_0` (SynthInstance.lean:114): `getMCtx`,
/// `mctx` being `MkTableKey.State`'s field 3.
#[lean_obj::lean_export("Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM._lam_0", boxed)]
pub fn mk_table_key_get_mctx(s: &Obj, s_owned: Obj) -> Obj {
    get_mctx(s, s_owned, 3)
}

/// `SynthInstance.MkTableKey.instMonadMCtxM._lam_1` (SynthInstance.lean:115): `modifyMCtx`.
#[lean_obj::lean_export("Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM._lam_1")]
pub fn mk_table_key_modify_mctx(f: Obj, s: Obj) -> Obj {
    modify_mctx(f, s, 3)
}

/// `instBudgetedBEqExprConfigCacheKey._lam_0 a b budget` (Basic.lean:529): the instance's
/// `beq`, a `BaseIO LBool` given as its constructor index (`false` 0, `true` 1, `undef` 2).
#[lean_obj::lean_export("Lean.Meta.instBudgetedBEqExprConfigCacheKey._lam_0", world, boxed)]
pub fn inst_budgeted_beq_expr_config_cache_key(a: &Obj, b: &Obj, budget: usize) -> u8 {
    use crate::data::data::budgeted_cache::BudgetedBEq as _;
    use lean_types::lean::data::l_bool::LBool;
    use lean_types::lean::meta::basic::ExprConfigCacheKey;
    match ExprConfigCacheKey::cast_ref(a).budgeted_beq(ExprConfigCacheKey::cast_ref(b), budget) {
        LBool::False => 0,
        LBool::True => 1,
        LBool::Undef => 2,
    }
}

/// `instBEqInstanceEntry._lam_0 e₁ e₂` (Instances.lean:67): `e₁.val == e₂.val` (Expr.eqv).
#[lean_obj::lean_export("Lean.Meta.instBEqInstanceEntry._lam_0", boxed)]
pub fn inst_beq_instance_entry(a: &Obj, b: &Obj) -> u8 {
    use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
    (InstanceEntry::cast_ref(a).val() == InstanceEntry::cast_ref(b).val()) as u8
}

lean_obj::import! {
    /// Init's `List.toString` without its erased type (`_redArg`): the element instance and the
    /// list, both owned.
    fn list_to_string_red_arg(inst: Obj, l: Obj) -> lean_obj::LString = "l_List_toString___redArg";
}

/// `RecursorInfo.instToString._lam_0` (RecursorInfo.lean:53), the instance's closed term giving
/// it the element `ToString` instances of `paramsPos` (`Option Nat`), `indicesPos` (`Nat`),
/// `produceMotive` (`Bool`) and `univLevelPos` (`RecursorUnivLevelPos`): one field per line
/// between braces, `motive` being `numParams`.
#[lean_obj::lean_export("Lean.Meta.RecursorInfo.instToString._lam_0")]
pub fn recursor_info_to_string(
    params_inst: Obj,
    indices_inst: Obj,
    produce_inst: Obj,
    univs_inst: Obj,
    info: Obj,
) -> Obj {
    let c = info.ctor().expect("a RecursorInfo");
    let name = |i: usize| {
        slean_init::core_data::init::data::to_string::name::name_to_string(
            lean_types::init::prelude::Name::cast_ref(c.field(i)).clone(),
            true,
        )
        .as_str()
        .to_owned()
    };
    let nat = |i: usize| lean_obj::Nat::cast_ref(c.field(i)).to_string();
    let len = |i: usize| {
        let mut n = 0usize;
        let mut l = c.field(i).clone();
        while let Some(cell) = l.ctor().map(|cc| cc.field(1).clone()) {
            n += 1;
            l = cell;
        }
        n
    };
    let list = |inst: Obj, i: usize| {
        list_to_string_red_arg(inst, c.field(i).clone())
            .as_str()
            .to_owned()
    };
    let bool_s = |b: u8| if b != 0 { "true" } else { "false" };
    let num_params = len(5);
    let mut s = String::new();
    s.push_str("{\n  name           := ");
    s.push_str(&name(0));
    s.push_str("\n  type           := ");
    s.push_str(&name(1));
    s.push_str("\n  univs          := ");
    s.push_str(&list(univs_inst, 2));
    s.push_str("\n  depElim        := ");
    s.push_str(bool_s(c.u8(0)));
    s.push_str("\n  recursive      := ");
    s.push_str(bool_s(c.u8(1)));
    s.push_str("\n  numArgs        := ");
    s.push_str(&nat(3));
    s.push_str(&format!("\n  numParams      := {num_params}"));
    s.push_str(&format!("\n  numIndices     := {}", len(6)));
    s.push_str(&format!("\n  numMinors      := {}", len(7)));
    s.push_str("\n  major          := ");
    s.push_str(&nat(4));
    s.push_str(&format!("\n  motive         := {num_params}"));
    s.push_str("\n  paramsAtMajor  := ");
    s.push_str(&list(params_inst, 5));
    s.push_str("\n  indicesAtMajor := ");
    s.push_str(&list(indices_inst, 6));
    s.push_str("\n  produceMotive  := ");
    s.push_str(&list(produce_inst, 7));
    s.push_str("\n}");
    lean_obj::LString::new(&s).into_obj()
}

type StRef<T> = lean_types::init::system::st::Ref<Obj, T>;
type CaState = lean_types::lean::meta::expr_def_eq::State;
type CaCtx = lean_types::lean::meta::expr_def_eq::Context;

/// The `ST.Ref` of `CheckAssignmentM`'s state. The state is a one-field structure, so the ref
/// holds the cache, an `Std.HashMap Expr Expr` at `Expr`'s hash and `Expr.eqv`.
fn ca_cache_ref(st: &StRef<CaState>) -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(st.as_obj().clone()).expect("an ST.Ref")
}

/// `instMonadCacheExprCheckAssignmentM`'s `findCached?` (ExprDefEq.lean:991): `(← get).cache.get?
/// e`, under the reader context and the state reference of `CheckAssignmentM`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM._private_1", io, boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn check_assignment_find_cached(
    e: &lean_types::lean::expr::Expr,
    _ctx: &CaCtx,
    st: &StRef<CaState>,
    _meta_ctx: &lean_types::lean::meta::basic::Context,
    _meta_st: &StRef<lean_types::lean::meta::basic::State>,
    _core_ctx: &lean_types::lean::core_m::Context,
    _core_st: &StRef<lean_types::lean::core_m::State>,
) -> Result<lean_types::Option<lean_types::lean::expr::Expr>, lean_types::lean::exception::Exception>
{
    use slean_rt::containers::HashMapExt as _;
    let cache: lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::lean::expr::Expr,
        lean_types::lean::expr::Expr,
    > = Value::from_obj(ca_cache_ref(st).get());
    Ok(lean_types::Option::from_option(cache.get(e).cloned()))
}

/// `instMonadCacheExprCheckAssignmentM`'s `cache` (ExprDefEq.lean:994): `modify fun s => { s with
/// cache := s.cache.insert e r }`, the map taken out of the reference while it is updated.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM._private_3", io, boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn check_assignment_cache(
    e: lean_types::lean::expr::Expr,
    r: lean_types::lean::expr::Expr,
    _ctx: &CaCtx,
    st: &StRef<CaState>,
    _meta_ctx: &lean_types::lean::meta::basic::Context,
    _meta_st: &StRef<lean_types::lean::meta::basic::State>,
    _core_ctx: &lean_types::lean::core_m::Context,
    _core_st: &StRef<lean_types::lean::core_m::State>,
) -> Result<(), lean_types::lean::exception::Exception> {
    use slean_rt::containers::HashMapExt as _;
    ca_cache_ref(st).modify(|m| {
        let cache: lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_types::lean::expr::Expr,
            lean_types::lean::expr::Expr,
        > = Value::from_obj(m);
        cache.insert(e, r).into_obj()
    });
    Ok(())
}

/// `CheckAssignment.findCached? e` (private, ExprDefEq.lean): the instance's `findCached?`
/// (inlined user code calls it by name).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignment.findCached?", io, boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn check_assignment_find_cached_private(
    e: &lean_types::lean::expr::Expr,
    ctx: &CaCtx,
    st: &StRef<CaState>,
    meta_ctx: &lean_types::lean::meta::basic::Context,
    meta_st: &StRef<lean_types::lean::meta::basic::State>,
    core_ctx: &lean_types::lean::core_m::Context,
    core_st: &StRef<lean_types::lean::core_m::State>,
) -> Result<lean_types::Option<lean_types::lean::expr::Expr>, lean_types::lean::exception::Exception>
{
    check_assignment_find_cached(e, ctx, st, meta_ctx, meta_st, core_ctx, core_st)
}

/// `CheckAssignment.cache e r` (private, ExprDefEq.lean): the instance's `cache`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignment.cache", io, boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn check_assignment_cache_private(
    e: lean_types::lean::expr::Expr,
    r: lean_types::lean::expr::Expr,
    ctx: &CaCtx,
    st: &StRef<CaState>,
    meta_ctx: &lean_types::lean::meta::basic::Context,
    meta_st: &StRef<lean_types::lean::meta::basic::State>,
    core_ctx: &lean_types::lean::core_m::Context,
    core_st: &StRef<lean_types::lean::core_m::State>,
) -> Result<(), lean_types::lean::exception::Exception> {
    check_assignment_cache(e, r, ctx, st, meta_ctx, meta_st, core_ctx, core_st)
}

/// `instToFormatUnificationHints._lam_0 inst h` (UnificationHint.lean, `format h.discrTree`), the
/// closure FR46's generated instance constant is: `DiscrTree.format` at the captured
/// `ToFormat Name`. `UnificationHints` is a one-field structure, so `h` is its tree.
#[lean_obj::lean_export("Lean.Meta.instToFormatUnificationHints._lam_0")]
pub fn inst_to_format_unification_hints(tofmt: Obj, h: Obj) -> Obj {
    crate::meta::discr_tree::basic::exports::format_e(Value::from_obj(tofmt), Value::from_obj(h))
        .into_obj()
}

/// `instToJsonSuggestionStyle._lam_0 s` (TryThis.lean: `SuggestionStyle := Json deriving
/// ToJson`), the closure FR46's generated instance constant is: the style is its JSON.
#[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instToJsonSuggestionStyle._lam_0", boxed)]
pub fn inst_to_json_suggestion_style(s: &Obj) -> Obj {
    s.clone()
}
