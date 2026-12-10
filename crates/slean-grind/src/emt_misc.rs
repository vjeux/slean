//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, part five, and
//! `Theorems.lean`'s `getProofWithFreshMVarLevels`: an E-matching theorem's proof with fresh
//! universe metavariables (taken for every instance), the pattern printer (`ppPattern`, with
//! `isAtomicPattern`), the symbol-priority set operations (`SymbolPriorities.contains`/`erase`),
//! the theorem-set queries (`EMatchTheorems.getKindsFor`, `containsWithSamePatterns`,
//! `ExtensionStateArray.containsWithSamePatterns`) and `isMatchCongrEqDeclName`.
//!
//! Safe code over MetaM / CoreM and lean-types views; entries from export!.

use crate::handles::Res;
use lean_containers::phash_map::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremKind, ExtensionState, ExtensionStateApi,
    SymbolPriorities, SymbolPrioritiesApi,
};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, Theorems};
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::{of_expr, of_str, of_text};
use slean_sym::name;

name! {
    OFFSET = "Lean.Grind.offset",
}

/// `getProofWithFreshMVarLevels thm` (`Theorems.lean`) for an E-matching theorem: its proof,
/// with its universe parameters (or, for a bare constant, the constant's) replaced by fresh
/// universe metavariables.
pub fn ematch_theorem_get_proof_with_fresh_mvar_levels(
    m: &mut MetaM<'_>,
    thm: &EMatchTheorem,
) -> Res<Expr> {
    let proof = thm.proof().clone();
    let us = thm.level_params();
    if let ExprView::Const { decl_name, .. } = proof.view() {
        if us.is_empty() {
            let info = slean_meta::imports::get_const_val(m, decl_name.clone())?;
            use lean_types::lean::declaration::ConstantValApi;
            if info.level_params().is_nil() {
                return Ok(proof);
            }
            return lean_calls::lean::meta::basic::mk_const_with_fresh_m_var_levels(
                m,
                decl_name.clone(),
            );
        }
    }
    if us.is_empty() {
        return Ok(proof);
    }
    let mut lvls = Vec::with_capacity(us.len());
    for _ in us.iter() {
        lvls.push(lean_calls::lean::meta::basic::mk_fresh_level_m_var(m)?);
    }
    Ok(
        lean_calls::lean::util::instantiate_level_params::instantiate_level_params_array(
            &proof,
            us.clone(),
            LArray::from_vec(lvls),
        ),
    )
}

/// `EMatchTheorem.getProofWithFreshMVarLevels`'s C entry signature.
pub fn entry_ematch_theorem_get_proof_with_fresh_mvar_levels(
    m: &mut MetaM<'_>,
    thm: EMatchTheorem,
) -> Res<Expr> {
    ematch_theorem_get_proof_with_fresh_mvar_levels(m, &thm)
}

/// `isAtomicPattern e` (private): a bound variable, the don't-care pattern or a ground pattern.
fn is_atomic_pattern(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Bvar { .. })
        || crate::e_match_theorem::is_pattern_dont_care(e)
        || crate::e_match_theorem::ground_pattern_q(e).get().is_some()
}

/// `ppPattern.ppArg arg`: atomic patterns bare, the others parenthesized.
fn pp_arg(arg: &Expr) -> MessageData {
    if is_atomic_pattern(arg) {
        pp_pattern(arg)
    } else {
        lean_calls::lean::message::paren(pp_pattern(arg))
    }
}

/// `ppPattern pattern`: `` `[e] `` for a ground pattern, `_`, `#i` for a pattern variable,
/// `lhs + k` for an offset, else the head applied to its printed arguments.
pub fn pp_pattern(pattern: &Expr) -> MessageData {
    if let Some(e) = crate::e_match_theorem::ground_pattern_q(pattern).get() {
        return m!("`[", of_expr(e), "]");
    }
    if crate::e_match_theorem::is_pattern_dont_care(pattern) {
        return m!("_");
    }
    if let ExprView::Bvar { de_bruijn_index } = pattern.view() {
        return m!("#", of_text(&de_bruijn_index.to_string()));
    }
    let mut args = Vec::new();
    let mut f = pattern;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    if args.len() == 2
        && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == OFFSET.get())
    {
        let lhs = pp_arg(&args[0]);
        let rhs = pp_pattern(&args[1]);
        return m!(lhs, " + ", rhs);
    }
    let mut r = m!(f.clone());
    for arg in &args {
        r = MessageData::compose(MessageData::compose(r, of_str(" ")), pp_arg(arg));
    }
    r
}

/// `ppPattern`'s C entry signature.
pub fn entry_pp_pattern(pattern: Expr) -> MessageData {
    pp_pattern(&pattern)
}

/// `SymbolPriorities.contains s declName`.
pub fn symbol_priorities_contains(s: &SymbolPriorities, decl_name: &Name) -> bool {
    PersistentHashMap::<Name, Nat>::cast_ref(s.map()).contains(decl_name)
}

/// `SymbolPriorities.erase s declName`.
pub fn symbol_priorities_erase(s: SymbolPriorities, decl_name: &Name) -> SymbolPriorities {
    let map = PersistentHashMap::<Name, Nat>::from_obj(s.map().clone());
    SymbolPriorities::mk(map.erase(decl_name).into_obj())
}

fn find_thms(s: &Theorems<lean_obj::Obj>, origin: &Origin) -> Vec<EMatchTheorem> {
    crate::theorems::find(s, origin)
        .iter()
        .map(|o| EMatchTheorem::cast_ref(o).clone())
        .collect()
}

/// `EMatchTheorems.getKindsFor s origin`.
pub fn ematch_theorems_get_kinds_for(
    s: &Theorems<lean_obj::Obj>,
    origin: &Origin,
) -> List<EMatchTheoremKind> {
    List::from_vec(
        find_thms(s, origin)
            .iter()
            .map(|t| t.kind().clone())
            .collect(),
    )
}

fn list_eq<T: Clone>(a: &List<T>, b: &List<T>, eq: impl Fn(&T, &T) -> bool) -> bool
where
    List<T>: Value,
    T: Value,
{
    let (a, b): (Vec<&T>, Vec<&T>) = (a.iter().collect(), b.iter().collect());
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| eq(x, y))
}

/// `EMatchTheorems.containsWithSamePatterns s origin patterns cnstrs`.
pub fn ematch_theorems_contains_with_same_patterns(
    s: &Theorems<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>,
    origin: &Origin,
    patterns: &List<Expr>,
    cnstrs: &List<lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraint>,
) -> bool {
    let s = Theorems::<lean_obj::Obj>::cast_ref(s.obj());
    find_thms(s, origin).iter().any(|thm| {
        list_eq(thm.patterns(), patterns, |a, b| a == b)
            && list_eq(thm.cnstrs(), cnstrs, |a, b| {
                lean_calls::lean::meta::tactic::grind::extension::inst_b_eq_e_match_theorem_constraint_beq(a, b)
            })
    })
}

/// `ExtensionStateArray.containsWithSamePatterns s origin patterns cnstrs`.
pub fn extension_state_array_contains_with_same_patterns(
    s: &LArray<ExtensionState>,
    origin: &Origin,
    patterns: &List<Expr>,
    cnstrs: &List<lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraint>,
) -> bool {
    s.iter().any(|st| {
        let thms =
            Theorems::<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>::cast_ref(
                st.ematch().as_obj(),
            );
        ematch_theorems_contains_with_same_patterns(thms, origin, patterns, cnstrs)
    })
}

/// `isMatchCongrEqDeclName declName`: `declName` is a matcher's congruence-equation name (the
/// matcher private or not).
pub fn is_match_congr_eq_decl_name(m: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use lean_types::init::prelude::NameView;
    let NameView::Str { pre, str } = decl_name.view() else {
        return Ok(false);
    };
    if !lean_calls::lean::meta::r#match::basic::is_congr_eqn_reserved_name_suffix(str.clone()) {
        return Ok(false);
    }
    let env = slean_core::rt::core_m::CoreOps::env(m);
    if lean_calls::lean::meta::r#match::matcher_info::is_matcher_core(env.clone(), pre.clone()) {
        return Ok(true);
    }
    let user = lean_calls::lean::private_name::private_to_user_name(pre.clone());
    Ok(lean_calls::lean::meta::r#match::matcher_info::is_matcher_core(env, user))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `SymbolPriorities.contains`'s C entry signature.
pub fn entry_symbol_priorities_contains(s: &SymbolPriorities, decl_name: &Name) -> bool {
    symbol_priorities_contains(s, decl_name)
}

/// `SymbolPriorities.erase`'s C entry signature.
pub fn entry_symbol_priorities_erase(s: SymbolPriorities, decl_name: &Name) -> SymbolPriorities {
    symbol_priorities_erase(s, decl_name)
}

/// `EMatchTheorems.getKindsFor`'s C entry signature.
pub fn entry_ematch_theorems_get_kinds_for(
    s: &Theorems<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>,
    origin: &Origin,
) -> List<EMatchTheoremKind> {
    ematch_theorems_get_kinds_for(Theorems::<lean_obj::Obj>::cast_ref(s.obj()), origin)
}

/// `isMatchCongrEqDeclName`'s C entry signature.
pub fn entry_is_match_congr_eq_decl_name(m: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
    is_match_congr_eq_decl_name(m, &decl_name)
}

// `EMatchTheoremKind.toSyntax`: the `grindMod` quotations, built as Lean elaborates them (kinds
// and atoms from the compiled closed constants; atoms at `SourceInfo.fromRef ref false`).

name! {
    K_GRIND_MOD = "Lean.Parser.Attr.grindMod",
    K_GRIND_EQ = "Lean.Parser.Attr.grindEq",
    K_GRIND_GEN = "Lean.Parser.Attr.grindGen",
    K_GRIND_EQ_RHS = "Lean.Parser.Attr.grindEqRhs",
    K_GRIND_EQ_BOTH = "Lean.Parser.Attr.grindEqBoth",
    K_GRIND_EQ_BWD = "Lean.Parser.Attr.grindEqBwd",
    K_GRIND_FWD = "Lean.Parser.Attr.grindFwd",
    K_GRIND_BWD = "Lean.Parser.Attr.grindBwd",
    K_GRIND_LR = "Lean.Parser.Attr.grindLR",
    K_GRIND_RL = "Lean.Parser.Attr.grindRL",
    K_GRIND_DEF = "Lean.Parser.Attr.grindDef",
    K_NULL = "null",
    K_PATTERN_IGNORE = "patternIgnore",
    K_GROUP = "group",
}

fn tok_kind(s: &str) -> Name {
    // `token.«s»`: the kind of a token alternative inside `patternIgnore`.
    let tok = Name::str(Name::anonymous(), lean_obj::LString::new("token"));
    Name::str(tok, lean_obj::LString::new(s))
}

/// `EMatchTheoremKind.toSyntax kind`: the attribute modifier of the kind.
pub fn ematch_theorem_kind_to_syntax(
    m: &mut CoreM<'_>,
    kind: &EMatchTheoremKind,
) -> Res<lean_types::init::prelude::Syntax> {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    use lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKindView as K;
    let r = slean_core::rt::core_m::CoreOps::ref_(m);
    let info = lean_calls::init::prelude::from_ref(&r, false);
    let node =
        |k: &Name, args: Vec<Syntax>| Syntax::node(info.clone(), k.clone(), LArray::from_vec(args));
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let opt = |g: bool| {
        if g {
            node(
                K_NULL.get(),
                vec![node(K_GRIND_GEN.get(), vec![atom("gen")])],
            )
        } else {
            node(K_NULL.get(), Vec::new())
        }
    };
    let ignore = |s: &str| {
        node(
            K_PATTERN_IGNORE.get(),
            vec![node(&tok_kind(s), vec![atom(s)])],
        )
    };
    let inner = match kind.view() {
        K::EqLhs { r#gen } => node(K_GRIND_EQ.get(), vec![atom("="), opt(r#gen)]),
        K::EqRhs { r#gen } => node(K_GRIND_EQ_RHS.get(), vec![atom("="), atom("_"), opt(r#gen)]),
        K::EqBoth { r#gen } => {
            let u = atom("_");
            node(
                K_GRIND_EQ_BOTH.get(),
                vec![u.clone(), atom("="), u, opt(r#gen)],
            )
        }
        K::EqBwd => node(
            K_GRIND_EQ_BWD.get(),
            vec![node(
                K_PATTERN_IGNORE.get(),
                vec![node(K_GROUP.get(), vec![atom("←"), atom("=")])],
            )],
        ),
        K::Fwd => node(K_GRIND_FWD.get(), vec![ignore("→")]),
        K::Bwd { r#gen } => node(K_GRIND_BWD.get(), vec![ignore("←"), opt(r#gen)]),
        K::LeftRight => node(K_GRIND_LR.get(), vec![ignore("=>")]),
        K::RightLeft => node(K_GRIND_RL.get(), vec![ignore("<=")]),
        K::Default { r#gen } => node(K_GRIND_DEF.get(), vec![ignore("."), opt(r#gen)]),
        _ => {
            use slean_core::rt::trace::TraceM;
            let msg = m.add_message_context(of_str("`grind` theorem kind is not a modifier"))?;
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
    };
    Ok(node(K_GRIND_MOD.get(), vec![inner]))
}

/// `EMatchTheoremKind.toSyntax`'s C entry signature.
pub fn entry_ematch_theorem_kind_to_syntax(
    m: &mut CoreM<'_>,
    kind: &EMatchTheoremKind,
) -> Res<lean_types::init::prelude::TSyntax> {
    let s = ematch_theorem_kind_to_syntax(m, kind)?;
    Ok(lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
}

/// `EMatchTheorems.eraseDecl s declName`: `declName` removed (a definition's equation theorems,
/// all required present), else the not-marked-with-`[grind]` error.
pub fn ematch_theorems_erase_decl(
    m: &mut MetaM<'_>,
    s: Theorems<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>,
    decl_name: Name,
) -> Res<Theorems<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>> {
    let decl_name = &decl_name;
    let s = &s;
    use lean_types::lean::meta::tactic::grind::theorems::Origin;
    let s = Theorems::<lean_obj::Obj>::cast_ref(s.obj()).clone();
    let back = |t: Theorems<lean_obj::Obj>| Theorems::from_obj(t.into_obj());
    let env = slean_core::rt::core_m::CoreOps::env(m.inner_mut());
    if !lean_calls::lean::original_const_kind::was_originally_theorem(env, decl_name.clone()) {
        let eqns = lean_calls::lean::meta::eqns::get_eqns_for_q(m, decl_name.clone())?;
        let Some(eqns) = eqns.get().cloned() else {
            return lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(m.inner_mut(), decl_name.clone());
        };
        let eqns: Vec<Name> = eqns.iter().cloned().collect();
        if !eqns
            .iter()
            .all(|eqn| crate::theorems::contains(&s, &Origin::decl(eqn.clone())))
        {
            return lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(m.inner_mut(), decl_name.clone());
        }
        let r = eqns
            .into_iter()
            .fold(s, |s, eqn| crate::theorems::erase(s, Origin::decl(eqn)));
        return Ok(back(r));
    }
    if !crate::theorems::contains(&s, &Origin::decl(decl_name.clone())) {
        return lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(m.inner_mut(), decl_name.clone());
    }
    Ok(back(crate::theorems::erase(
        s,
        Origin::decl(decl_name.clone()),
    )))
}

/// `hashEMatchTheoremPtr thm` (`EMatchTheoremPtr.lean`): the theorem's address `>>> 3`.
pub fn hash_ematch_theorem_ptr(
    thm: &lean_types::lean::meta::tactic::grind::extension::EMatchTheorem,
) -> u64 {
    (thm.obj().addr() as u64) >> 3
}

static ORIGIN_DEFAULT: lean_obj::LeanLazy<lean_types::lean::meta::tactic::grind::theorems::Origin> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi};
        // `deriving Inhabited` on an inductive: its first constructor over `default`s.
        Origin::decl(Name::anonymous())
    });

/// `instInhabitedOrigin.default` (`Theorems.lean`): `.decl default`, built once.
pub fn inst_inhabited_origin_default() -> lean_types::lean::meta::tactic::grind::theorems::Origin {
    ORIGIN_DEFAULT.get().clone()
}

static EMATCH_THEOREM_KIND_DEFAULT: lean_obj::LeanLazy<lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::lean::meta::tactic::grind::extension::{EMatchTheoremKind, EMatchTheoremKindApi};
        EMatchTheoremKind::eq_lhs(false)
    });

/// `instInhabitedEMatchTheoremKind.default` (`Extension.lean`): `.eqLhs default`, built once.
pub fn inst_inhabited_ematch_theorem_kind_default() -> lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind {
    EMATCH_THEOREM_KIND_DEFAULT.get().clone()
}

static EMATCH_THEOREM_DEFAULT: lean_obj::LeanLazy<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::InhabitedApi;
        use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
        // `deriving Inhabited` on a structure: `{}` with each field's default, `default` for the
        // rest (`Extension.lean`).
        EMatchTheorem::mk(
            LArray::from_vec(Vec::new()),
            lean_calls::lean::expr::INST_INHABITED_EXPR.get().default().clone(),
            Nat::small(0),
            List::nil(),
            List::nil(),
            inst_inhabited_origin_default(),
            inst_inhabited_ematch_theorem_kind_default(),
            false,
            List::nil(),
        )
    });

/// `instInhabitedEMatchTheorem.default` (`Extension.lean`), built once.
pub fn inst_inhabited_ematch_theorem_default() -> lean_types::lean::meta::tactic::grind::extension::EMatchTheorem {
    EMATCH_THEOREM_DEFAULT.get().clone()
}
