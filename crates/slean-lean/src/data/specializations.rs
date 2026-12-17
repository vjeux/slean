//! Library functions at the instances Lean's specialization cache hands to compiled code
//! downstream (spec 016 FR53's downstream targets: Mathlib's objects call these specializations
//! by symbol), hand-ported from their generic declarations' sources (spec 006 DEC-7): each is the
//! generic function at fixed instances, so it runs the Rust port of that function.

use lean_containers::phash_map::PersistentHashMapExt as _;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::MVarId;

/// A `Lean.Option α` (Lean/Data/Options.lean): its `name` and `defValue`.
fn option_parts(opt: &Obj) -> (&Name, &Obj) {
    let c = opt.ctor().expect("a Lean.Option");
    (Name::cast_ref(c.field(0)), c.field(1))
}

/// `Lean.Option.get opts opt` at `Bool` (`opts.get opt.name opt.defValue`, Lean/Data/Options.lean):
/// the option's value when it is set to a Boolean, else its default.
#[lean_obj::lean_export(
    "Lean.Option.get._at_._private.Lean.Compiler.LCNF.Visibility.0.Lean.Compiler.LCNF.checkMeta.go.spec_1",
    boxed
)]
#[lean_obj::lean_export(
    "Lean.Option.get._at_._private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.isRflTheoremCore.spec_1",
    boxed
)]
#[lean_obj::lean_export("Lean.Option.get._at_.Lean.Meta.Simp.discharge?'.spec_3", boxed)]
pub fn option_get_bool(opts: &Obj, opt: &Obj) -> u8 {
    let (name, def) = option_parts(opt);
    u8::from(crate::data::data::options::get_bool(
        Options::cast_ref(opts),
        name,
        def.unbox() == Some(1),
    ))
}

/// `Lean.Option.get opts opt` at `Nat`: the option's value when it is set to a number, else its
/// default.
#[lean_obj::lean_export(
    "Lean.Option.get._at_._private.Lean.Compiler.LCNF.Visibility.0.Lean.Compiler.LCNF.shouldExportBody.spec_0",
    boxed
)]
#[lean_obj::lean_export(
    "Lean.Option.get._at_._private.Lean.Util.Trace.0.Lean.withTraceNode.postCallback._at_.Lean.Meta.Simp.discharge?'.spec_4.spec_7",
    boxed
)]
pub fn option_get_nat(opts: &Obj, opt: &Obj) -> Obj {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::data::kv_map::DataValueView;
    let (name, def) = option_parts(opt);
    match crate::data::data::options::find_q(Options::cast_ref(opts), name).get() {
        Some(v) => match v.view() {
            DataValueView::OfNat { v } => v.clone().into_obj(),
            _ => def.clone(),
        },
        None => def.clone(),
    }
}

/// `PersistentHashMap.empty` (Lean/Data/PersistentHashMap.lean), at any key and value.
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.empty._at_.Lean.Elab.Tactic.mkSimpContext.spec_1._redArg",
    world,
    boxed
)]
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.empty._at_.Lean.Elab.Tactic.mkSimpContext.spec_0._redArg",
    world,
    boxed
)]
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.empty._at_._private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2.spec_1._redArg",
    world,
    boxed
)]
pub fn persistent_hash_map_empty() -> Obj {
    PersistentHashMap::<Name, Obj>::empty().into_obj()
}

/// `m.contains k` of a `PersistentHashMap` keyed by `MVarId`s (`MVarId.isAssigned`'s
/// `eAssignment.contains`). spec 016 FR53: the key hashes by `MVarId`'s derived `Hashable`
/// (`mixHash 0 (hash name)`), not its name's hash; a name-keyed lookup misses every entry.
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.contains._at_.Lean.MVarId.isAssigned._at_.Lean.Meta.synthAppInstances.spec_0.spec_0._redArg",
    boxed
)]
pub fn persistent_hash_map_contains_mvar_id(m: &Obj, k: &Obj) -> u8 {
    u8::from(PersistentHashMap::<MVarId, Obj>::cast_ref(m).contains(MVarId::cast_ref(k)))
}

/// `m.insert k v` of a `PersistentHashMap` keyed by `MVarId`s (`MVarId.assign`'s and
/// `assignExp`'s `eAssignment.insert`), hashed by `MVarId`'s derived `Hashable`.
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.insert._at_.Lean.MVarId.assign._at_.Lean.MVarId.apply.spec_1.spec_1._redArg"
)]
#[lean_obj::lean_export("Lean.PersistentHashMap.insert._at_.Lean.assignExp.spec_0._redArg")]
pub fn persistent_hash_map_insert_mvar_id(m: Obj, k: Obj, v: Obj) -> Obj {
    PersistentHashMap::<MVarId, Obj>::from_obj(m)
        .insert(MVarId::from_obj(k), v)
        .into_obj()
}

/// `Std.HashMap.get? m k` keyed by names, as `Std.DHashMap.Internal.Raw₀.Const.get?` takes it
/// (`Environment.getModuleIdxFor?`'s `const2ModIdx.get?` in `recordExtraModUseFromDecl`): the value
/// under `k`, if any.
#[lean_obj::lean_export(
    "Std.DHashMap.Internal.Raw₀.Const.get?._at_.Lean.recordExtraModUseFromDecl._at_._private.Lean.Compiler.LCNF.Visibility.0.Lean.Compiler.LCNF.checkTemplateVisibility.go.spec_1.spec_4._redArg",
    boxed
)]
pub fn hash_map_get_q_name(m: &Obj, k: &Obj) -> Obj {
    let ops = lean_containers::key::Static::<Name>::OPS;
    match lean_containers::hash_map::raw::find_entry(&ops, m, k) {
        Some((_, v)) => Obj::new_ctor(1, [v.clone()], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `Except ε α`'s outcome (`Except.error` is constructor 0, `Except.ok` constructor 1): the
/// success's value, `None` for an exception.
fn except_ok(r: &Obj) -> Option<&Obj> {
    let c = r.ctor().expect("an Except");
    (c.tag() == 1).then(|| c.field(0))
}

/// `TraceResult` (Lean/Message.lean): `success` 0, `failure` 1, `error` 2.
const SUCCESS: u8 = 0;
const FAILURE: u8 = 1;
const ERROR: u8 = 2;

/// `instExceptToTraceResultBool`'s `toTraceResult` (Lean/Util/Trace.lean; `_redArg._lam_0`):
/// `.error` for an exception, `.success` for `true`, `.failure` for `false`.
#[lean_obj::lean_export("Lean.instExceptToTraceResultBool._redArg._lam_0", boxed)]
pub fn except_to_trace_result_bool(r: &Obj) -> u8 {
    match except_ok(r) {
        None => ERROR,
        Some(b) if b.unbox() == Some(1) => SUCCESS,
        Some(_) => FAILURE,
    }
}

/// `instExceptToTraceResultOption`'s `toTraceResult` (`_redArg._lam_0`): `.error` for an
/// exception, `.success` for `some`, `.failure` for `none`.
#[lean_obj::lean_export("Lean.instExceptToTraceResultOption._redArg._lam_0", boxed)]
pub fn except_to_trace_result_option(r: &Obj) -> u8 {
    match except_ok(r) {
        None => ERROR,
        Some(o) if o.is_scalar() => FAILURE,
        Some(_) => SUCCESS,
    }
}

/// `instExceptToTraceResultExpr`'s `toTraceResult` (`_redArg._lam_0`): `.error` for an
/// exception, `.failure` for an expression with a synthetic `sorry`, else `.success`.
#[lean_obj::lean_export("Lean.instExceptToTraceResultExpr._redArg._lam_0", boxed)]
pub fn except_to_trace_result_expr(r: &Obj) -> u8 {
    match except_ok(r) {
        None => ERROR,
        Some(e)
            if crate::data::util::sorry::has_synthetic_sorry(
                lean_types::lean::expr::Expr::cast_ref(e),
            ) =>
        {
            FAILURE
        }
        Some(_) => SUCCESS,
    }
}

/// The low-priority `instExceptToTraceResult`'s `toTraceResult` (`_redArg._lam_0`): `.error` for
/// an exception, else `.success`.
#[lean_obj::lean_export("Lean.instExceptToTraceResult._redArg._lam_0", boxed)]
pub fn except_to_trace_result(r: &Obj) -> u8 {
    match except_ok(r) {
        None => ERROR,
        Some(_) => SUCCESS,
    }
}

/// `Std.DTreeMap.Internal.Impl.contains k t` of an `FVarIdSet` (`Std.TreeSet FVarId`, ordered by
/// `Name.quickCmp` of the ids; an `FVarId` is its name): whether `k` is in the set
/// (`generalizeVars`'s `forbidden1.contains userFVarId`).
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.contains._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.generalizeVars.spec_0._redArg",
    boxed
)]
pub fn fvar_id_set_contains(k: &Obj, t: &Obj) -> u8 {
    use lean_containers::TreeMapExt as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    u8::from(
        TreeMap::<Name, Obj>::cast_ref(t)
            .contains(lean_containers::name::quick_cmp, Name::cast_ref(k)),
    )
}

/// `Std.DTreeMap.Internal.Impl.foldl` pushing each id of the `FVarIdSet` `t` onto the array
/// `init`, in order (`Std.TreeSet.toArray`, Std/Data/TreeSet/Basic.lean, specialized in
/// `generalizeVars`'s `sortFVarIds s.toArray`, whose `init` is `Array.emptyWithCapacity s.size`;
/// Lean/Elab/Tactic/Induction.lean): `init` with `t`'s ids appended. It was ported as the union's
/// `insertMany` once, which took the array for a tree (industry20, Dec 16:
/// `QuantumInfo.ForMathlib.Majorization` panicked "Std.TreeMap: not a tree node").
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.foldlM._at_.Std.DTreeMap.Internal.Impl.foldl._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.generalizeVars.spec_2.spec_2"
)]
pub fn fvar_id_set_to_array(init: Obj, t: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    TreeMap::<Name, Obj>::cast_ref(&t)
        .foldl(lean_obj::LArray::<Obj>::from_obj(init), |acc, k, _| {
            acc.push(k.clone().into_obj())
        })
        .into_obj()
}

/// `Lean.Option.register name decl ref` at `Bool` (Lean/Data/Options.lean): the option declared
/// (`registerOption` of its name, declaring constant `ref`, default as a `DataValue`, description
/// and deprecation), then the `Lean.Option` of its name and default; an `EIO` result.
#[lean_obj::lean_export(
    "Lean.Option.register._at_._private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.838478111._hygCtx._hyg.4.spec_0",
    world,
    boxed
)]
pub fn option_register_bool(name: Obj, decl: &Obj, r: Obj) -> Obj {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _};
    use lean_types::lean::data::options::{OptionDecl, OptionDeclApi as _};
    let c = decl.ctor().expect("a Lean.Option.Decl");
    let (def, descr, depr) = (c.field(0).clone(), c.field(1).clone(), c.field(2).clone());
    let od = OptionDecl::mk(
        Name::from_obj(name.clone()),
        Name::from_obj(r),
        DataValue::of_bool(def.unbox() == Some(1)),
        lean_obj::LString::from_obj(descr),
        lean_types::Option::from_obj(depr),
    );
    match crate::data::data::options::register_option(Name::from_obj(name.clone()), od) {
        Ok(_) => lean_obj::closure::est_out(Ok(Obj::new_ctor(0, [name, def], 0).finish())),
        Err(e) => lean_obj::closure::est_out(Err(e.into_obj())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_containers::TreeMapExt as _;
    use lean_obj::LString;
    use lean_types::init::prelude::{NameApi as _, NameView};
    use lean_types::lean_std::data::tree_map::basic::TreeMap;

    /// spec 016 FR53: `generalizeVars`'s `s.toArray` specialization pushes the set's ids onto the
    /// array it is given, in the set's order (`Name.quickCmp`), after what the array holds; it
    /// takes an array, not a second set (Dec 16: ported as a union, it panicked on industry20).
    #[test]
    fn fvar_id_set_to_array_appends_the_ids_in_order() {
        let name = |s: &str| Name::str(Name::anonymous(), LString::new(s));
        let set = ["x", "h", "a", "y"]
            .iter()
            .fold(TreeMap::<Name, Obj>::empty(), |t, s| {
                t.insert(lean_containers::name::quick_cmp, name(s), Obj::boxed(0))
            });
        let mut want: Vec<Name> = ["x", "h", "a", "y"].iter().map(|s| name(s)).collect();
        want.sort_by(lean_containers::name::quick_cmp);
        let start = lean_obj::LArray::<Obj>::new().push(name("first").into_obj());
        let out = fvar_id_set_to_array(start.into_obj(), set.into_obj());
        let out = lean_obj::LArray::<Obj>::from_obj(out);
        let text = |n: &Name| match n.view() {
            NameView::Str { str, .. } => str.as_str().to_string(),
            _ => String::new(),
        };
        let got: Vec<String> = out.iter().map(|o| text(Name::cast_ref(o))).collect();
        let mut expected = vec!["first".to_string()];
        expected.extend(want.iter().map(text));
        assert_eq!(got, expected);
        let empty = fvar_id_set_to_array(
            lean_obj::LArray::<Obj>::new().into_obj(),
            TreeMap::<Name, Obj>::empty().into_obj(),
        );
        assert!(lean_obj::LArray::<Obj>::from_obj(empty).is_empty());
    }
}
