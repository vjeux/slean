//! Lean's `ConstantInfo` as the one Rust type for a constant (`slean_term::decl`), and back. Its names, terms and
//! counts stay Lean's objects here; [`decl::ConstantInfo::map`] makes a store's, a file's or an export's of them.

#![forbid(unsafe_code)]

use lean_obj::Nat;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{self as obj, ConstantInfoApi, QuotValApi, RecursorRuleApi, *};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_term::decl;

/// A constant of Lean's, its parts where they lie in the object.
pub type Constant<'a> = decl::ConstantInfo<&'a Name, &'a Expr, &'a Nat>;

fn names(ns: &List<Name>) -> Vec<&Name> {
    ns.iter().collect()
}

fn cval(v: &obj::ConstantVal) -> decl::ConstantVal<&Name, &Expr> {
    decl::ConstantVal {
        name: v.name(),
        level_params: names(v.level_params()),
        ty: v.r#type(),
    }
}

/// `v`'s parts.
pub fn inductive(v: &obj::InductiveVal) -> decl::InductiveVal<&Name, &Expr, &Nat> {
    decl::InductiveVal {
        cval: cval(v.to_constant_val()),
        num_params: v.num_params(),
        num_indices: v.num_indices(),
        all: names(v.all()),
        ctors: names(v.ctors()),
        num_nested: v.num_nested(),
        is_rec: v.is_rec(),
        is_unsafe: v.is_unsafe(),
        is_reflexive: v.is_reflexive(),
    }
}

/// `v`'s parts.
pub fn constructor(v: &obj::ConstructorVal) -> decl::ConstructorVal<&Name, &Expr, &Nat> {
    decl::ConstructorVal {
        cval: cval(v.to_constant_val()),
        induct: v.induct(),
        cidx: v.cidx(),
        num_params: v.num_params(),
        num_fields: v.num_fields(),
        is_unsafe: v.is_unsafe(),
    }
}

/// `v`'s parts.
pub fn recursor(v: &obj::RecursorVal) -> decl::RecursorVal<&Name, &Expr, &Nat> {
    let rule = |r| {
        let r: &obj::RecursorRule = r;
        decl::RecursorRule {
            ctor: r.ctor(),
            nfields: r.nfields(),
            rhs: r.rhs(),
        }
    };
    decl::RecursorVal {
        cval: cval(v.to_constant_val()),
        all: names(v.all()),
        num_params: v.num_params(),
        num_indices: v.num_indices(),
        num_motives: v.num_motives(),
        num_minors: v.num_minors(),
        rules: v.rules().iter().map(rule).collect(),
        k: v.k(),
        is_unsafe: v.is_unsafe(),
    }
}

/// `v`'s parts.
pub fn definition(v: &obj::DefinitionVal) -> decl::DefinitionVal<&Name, &Expr> {
    decl::DefinitionVal {
        cval: cval(v.to_constant_val()),
        value: v.value(),
        hints: match v.hints().view() {
            ReducibilityHintsView::Opaque => decl::ReducibilityHints::Opaque,
            ReducibilityHintsView::Abbrev => decl::ReducibilityHints::Abbrev,
            ReducibilityHintsView::Regular { a0 } => decl::ReducibilityHints::Regular(a0),
            ReducibilityHintsView::_Phantom(..) => unreachable!(),
        },
        safety: match v.safety() {
            obj::DefinitionSafety::Unsafe => decl::DefinitionSafety::Unsafe,
            obj::DefinitionSafety::Safe => decl::DefinitionSafety::Safe,
            obj::DefinitionSafety::Partial => decl::DefinitionSafety::Partial,
        },
        all: names(v.all()),
    }
}

/// `v`'s parts.
pub fn axiom(v: &obj::AxiomVal) -> decl::AxiomVal<&Name, &Expr> {
    decl::AxiomVal {
        cval: cval(v.to_constant_val()),
        is_unsafe: v.is_unsafe(),
    }
}

/// `v`'s parts.
pub fn theorem(v: &obj::TheoremVal) -> decl::TheoremVal<&Name, &Expr> {
    decl::TheoremVal {
        cval: cval(v.to_constant_val()),
        value: v.value(),
        all: names(v.all()),
    }
}

/// `v`'s parts.
pub fn opaque(v: &obj::OpaqueVal) -> decl::OpaqueVal<&Name, &Expr> {
    decl::OpaqueVal {
        cval: cval(v.to_constant_val()),
        value: v.value(),
        is_unsafe: v.is_unsafe(),
        all: names(v.all()),
    }
}

/// The parts of Lean's constant `c`, for who doesn't look into a theorem's proof.
pub fn constant_as_stated(c: &obj::ConstantInfo) -> Constant<'_> {
    match c.view() {
        ConstantInfoView::ThmInfo { val } => decl::ConstantInfo::Thm(decl::TheoremVal {
            cval: cval(val.to_constant_val()),
            value: val.value_unrecorded(),
            all: names(val.all()),
        }),
        _ => constant(c),
    }
}

/// The parts of Lean's constant `c`.
pub fn constant(c: &obj::ConstantInfo) -> Constant<'_> {
    match c.view() {
        ConstantInfoView::AxiomInfo { val } => decl::ConstantInfo::Axiom(axiom(val)),
        ConstantInfoView::DefnInfo { val } => decl::ConstantInfo::Defn(definition(val)),
        ConstantInfoView::ThmInfo { val } => decl::ConstantInfo::Thm(theorem(val)),
        ConstantInfoView::OpaqueInfo { val } => decl::ConstantInfo::Opaque(opaque(val)),
        ConstantInfoView::QuotInfo { val } => decl::ConstantInfo::Quot(decl::QuotVal {
            cval: cval(val.to_constant_val()),
            kind: match val.kind() {
                obj::QuotKind::Type => decl::QuotKind::Type,
                obj::QuotKind::Ctor => decl::QuotKind::Ctor,
                obj::QuotKind::Lift => decl::QuotKind::Lift,
                obj::QuotKind::Ind => decl::QuotKind::Ind,
            },
        }),
        ConstantInfoView::InductInfo { val } => decl::ConstantInfo::Induct(inductive(val)),
        ConstantInfoView::CtorInfo { val } => decl::ConstantInfo::Ctor(constructor(val)),
        ConstantInfoView::RecInfo { val } => decl::ConstantInfo::Rec(recursor(val)),
        ConstantInfoView::_Phantom(..) => unreachable!(),
    }
}

/// Lean's object for `c`.
pub fn constant_obj(c: decl::ConstantInfo<Name, Expr, Nat>) -> obj::ConstantInfo {
    let list = List::from_vec;
    let cval = |v: decl::ConstantVal<Name, Expr>| {
        obj::ConstantVal::mk(v.name, List::from_vec(v.level_params), v.ty)
    };
    match c {
        decl::ConstantInfo::Axiom(v) => {
            obj::ConstantInfo::axiom_info(obj::AxiomVal::mk(cval(v.cval), v.is_unsafe))
        }
        decl::ConstantInfo::Defn(v) => obj::ConstantInfo::defn_info(obj::DefinitionVal::mk(
            cval(v.cval),
            v.value,
            match v.hints {
                decl::ReducibilityHints::Opaque => obj::ReducibilityHints::opaque(),
                decl::ReducibilityHints::Abbrev => obj::ReducibilityHints::abbrev(),
                decl::ReducibilityHints::Regular(h) => obj::ReducibilityHints::regular(h),
            },
            match v.safety {
                decl::DefinitionSafety::Unsafe => obj::DefinitionSafety::Unsafe,
                decl::DefinitionSafety::Safe => obj::DefinitionSafety::Safe,
                decl::DefinitionSafety::Partial => obj::DefinitionSafety::Partial,
            },
            list(v.all),
        )),
        decl::ConstantInfo::Thm(v) => {
            obj::ConstantInfo::thm_info(obj::TheoremVal::mk(cval(v.cval), v.value, list(v.all)))
        }
        decl::ConstantInfo::Opaque(v) => {
            let (cv, all) = (cval(v.cval), list(v.all));
            obj::ConstantInfo::opaque_info(obj::OpaqueVal::mk(cv, v.value, v.is_unsafe, all))
        }
        decl::ConstantInfo::Quot(v) => obj::ConstantInfo::quot_info(obj::QuotVal::mk(
            cval(v.cval),
            match v.kind {
                decl::QuotKind::Type => obj::QuotKind::Type,
                decl::QuotKind::Ctor => obj::QuotKind::Ctor,
                decl::QuotKind::Lift => obj::QuotKind::Lift,
                decl::QuotKind::Ind => obj::QuotKind::Ind,
            },
        )),
        decl::ConstantInfo::Induct(v) => obj::ConstantInfo::induct_info(obj::InductiveVal::mk(
            cval(v.cval),
            v.num_params,
            v.num_indices,
            list(v.all),
            list(v.ctors),
            v.num_nested,
            v.is_rec,
            v.is_unsafe,
            v.is_reflexive,
        )),
        decl::ConstantInfo::Ctor(v) => obj::ConstantInfo::ctor_info(obj::ConstructorVal::mk(
            cval(v.cval),
            v.induct,
            v.cidx,
            v.num_params,
            v.num_fields,
            v.is_unsafe,
        )),
        decl::ConstantInfo::Rec(v) => {
            let rule = |r: decl::RecursorRule<Name, Expr, Nat>| {
                obj::RecursorRule::mk(r.ctor, r.nfields, r.rhs)
            };
            obj::ConstantInfo::rec_info(obj::RecursorVal::mk(
                cval(v.cval),
                list(v.all),
                v.num_params,
                v.num_indices,
                v.num_motives,
                v.num_minors,
                List::from_vec(v.rules.into_iter().map(rule).collect()),
                v.k,
                v.is_unsafe,
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::LString;
    use lean_types::init::prelude::NameView;
    use lean_types::lean::expr::ExprView;
    use slean_term::decl::Valued;

    fn name(s: &str) -> Name {
        Name::str(Name::anonymous(), LString::new(s))
    }

    fn term(s: &str) -> Expr {
        Expr::r#const(name(s), List::nil())
    }

    fn list(ns: &[&str]) -> List<Name> {
        List::from_vec(ns.iter().map(|n| name(n)).collect())
    }

    /// A constant's parts in words: a count with what it's asked for as, a value with whose it is.
    struct Words;

    impl<'a> decl::Parts<&'a Name, &'a Expr, &'a Nat> for Words {
        type Name = String;
        type Expr = String;
        type Count = String;
        type Error = ();
        fn name(&mut self, n: &'a Name) -> Result<String, ()> {
            match n.view() {
                NameView::Str { str, .. } => Ok(str.as_str().to_string()),
                _ => Err(()),
            }
        }
        fn expr(&mut self, e: &'a Expr) -> Result<String, ()> {
            match e.view() {
                ExprView::Const { decl_name, .. } => self.name(decl_name),
                _ => Err(()),
            }
        }
        fn value(&mut self, e: &'a Expr, of: Valued) -> Result<String, ()> {
            Ok(format!("{of:?}: {}", self.expr(e)?))
        }
        fn count(&mut self, c: &'a Nat, what: &'static str) -> Result<String, ()> {
            Ok(format!("{what} = {c}"))
        }
    }

    /// A constant's parts, each once more.
    struct Again;

    impl<'a> decl::Parts<&'a Name, &'a Expr, &'a Nat> for Again {
        type Name = Name;
        type Expr = Expr;
        type Count = Nat;
        type Error = ();
        fn name(&mut self, n: &'a Name) -> Result<Name, ()> {
            Ok(n.clone())
        }
        fn expr(&mut self, e: &'a Expr) -> Result<Expr, ()> {
            Ok(e.clone())
        }
        fn count(&mut self, c: &'a Nat, _: &'static str) -> Result<Nat, ()> {
            Ok(c.clone())
        }
    }

    type InWords = decl::ConstantInfo<String, String, String>;

    fn words(ns: &[&str]) -> Vec<String> {
        ns.iter().map(|n| n.to_string()).collect()
    }

    /// Constants of every kind, and what each is, written out by hand. No two fields of one hold the same, and of its flags
    /// one is set at a time.
    fn constants() -> Vec<(obj::ConstantInfo, InWords)> {
        let cv = || obj::ConstantVal::mk(name("c"), list(&["u", "v"]), term("type"));
        let cval = || decl::ConstantVal {
            name: "c".into(),
            level_params: words(&["u", "v"]),
            ty: "type".into(),
        };
        let n = Nat::from_u64;
        let mut all = vec![(
            obj::ConstantInfo::thm_info(obj::TheoremVal::mk(
                cv(),
                term("proof"),
                list(&["t", "s"]),
            )),
            decl::ConstantInfo::Thm(decl::TheoremVal {
                cval: cval(),
                value: "Theorem: proof".into(),
                all: words(&["t", "s"]),
            }),
        )];
        for is_unsafe in [false, true] {
            all.push((
                obj::ConstantInfo::axiom_info(obj::AxiomVal::mk(cv(), is_unsafe)),
                decl::ConstantInfo::Axiom(decl::AxiomVal {
                    cval: cval(),
                    is_unsafe,
                }),
            ));
            all.push((
                obj::ConstantInfo::opaque_info(obj::OpaqueVal::mk(
                    cv(),
                    term("value"),
                    is_unsafe,
                    list(&["o"]),
                )),
                decl::ConstantInfo::Opaque(decl::OpaqueVal {
                    cval: cval(),
                    value: "Opaque: value".into(),
                    is_unsafe,
                    all: words(&["o"]),
                }),
            ));
            all.push((
                obj::ConstantInfo::ctor_info(obj::ConstructorVal::mk(
                    cv(),
                    name("I"),
                    n(3),
                    n(5),
                    n(7),
                    is_unsafe,
                )),
                decl::ConstantInfo::Ctor(decl::ConstructorVal {
                    cval: cval(),
                    induct: "I".into(),
                    cidx: "cidx = 3".into(),
                    num_params: "numParams = 5".into(),
                    num_fields: "numFields = 7".into(),
                    is_unsafe,
                }),
            ));
        }
        for (safety, there) in [
            (
                obj::DefinitionSafety::Unsafe,
                decl::DefinitionSafety::Unsafe,
            ),
            (obj::DefinitionSafety::Safe, decl::DefinitionSafety::Safe),
            (
                obj::DefinitionSafety::Partial,
                decl::DefinitionSafety::Partial,
            ),
        ] {
            for (hints, as_there) in [
                (
                    obj::ReducibilityHints::opaque(),
                    decl::ReducibilityHints::Opaque,
                ),
                (
                    obj::ReducibilityHints::abbrev(),
                    decl::ReducibilityHints::Abbrev,
                ),
                (
                    obj::ReducibilityHints::regular(11),
                    decl::ReducibilityHints::Regular(11),
                ),
            ] {
                all.push((
                    obj::ConstantInfo::defn_info(obj::DefinitionVal::mk(
                        cv(),
                        term("value"),
                        hints,
                        safety,
                        list(&["d", "e"]),
                    )),
                    decl::ConstantInfo::Defn(decl::DefinitionVal {
                        cval: cval(),
                        value: "Definition: value".into(),
                        hints: as_there,
                        safety: there,
                        all: words(&["d", "e"]),
                    }),
                ));
            }
        }
        for (kind, there) in [
            (obj::QuotKind::Type, decl::QuotKind::Type),
            (obj::QuotKind::Ctor, decl::QuotKind::Ctor),
            (obj::QuotKind::Lift, decl::QuotKind::Lift),
            (obj::QuotKind::Ind, decl::QuotKind::Ind),
        ] {
            all.push((
                obj::ConstantInfo::quot_info(obj::QuotVal::mk(cv(), kind)),
                decl::ConstantInfo::Quot(decl::QuotVal {
                    cval: cval(),
                    kind: there,
                }),
            ));
        }
        for (is_rec, is_unsafe, is_reflexive) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            all.push((
                obj::ConstantInfo::induct_info(obj::InductiveVal::mk(
                    cv(),
                    n(3),
                    n(5),
                    list(&["I", "J"]),
                    list(&["mk", "nil", "cons"]),
                    n(7),
                    is_rec,
                    is_unsafe,
                    is_reflexive,
                )),
                decl::ConstantInfo::Induct(decl::InductiveVal {
                    cval: cval(),
                    num_params: "numParams = 3".into(),
                    num_indices: "numIndices = 5".into(),
                    all: words(&["I", "J"]),
                    ctors: words(&["mk", "nil", "cons"]),
                    num_nested: "numNested = 7".into(),
                    is_rec,
                    is_unsafe,
                    is_reflexive,
                }),
            ));
        }
        for (k, is_unsafe) in [(true, false), (false, true)] {
            let rule =
                |c: &str, fields, rhs: &str| obj::RecursorRule::mk(name(c), n(fields), term(rhs));
            let in_words = |c: &str, fields: &str, rhs: &str| decl::RecursorRule {
                ctor: c.into(),
                nfields: fields.into(),
                rhs: rhs.into(),
            };
            all.push((
                obj::ConstantInfo::rec_info(obj::RecursorVal::mk(
                    cv(),
                    list(&["I", "J"]),
                    n(3),
                    n(5),
                    n(7),
                    n(9),
                    List::from_vec(vec![rule("nil", 0, "a"), rule("cons", 2, "b")]),
                    k,
                    is_unsafe,
                )),
                decl::ConstantInfo::Rec(decl::RecursorVal {
                    cval: cval(),
                    all: words(&["I", "J"]),
                    num_params: "numParams = 3".into(),
                    num_indices: "numIndices = 5".into(),
                    num_motives: "numMotives = 7".into(),
                    num_minors: "numMinors = 9".into(),
                    rules: vec![
                        in_words("nil", "nfields = 0", "a"),
                        in_words("cons", "nfields = 2", "b"),
                    ],
                    k,
                    is_unsafe,
                }),
            ));
        }
        all
    }

    /// spec 014 FR15: each field of a constant of Lean's is that field in Rust and in another form, asked for as what it
    /// is, and that field again in Lean's object made of it.
    #[test]
    fn each_field_of_a_constant_is_itself_in_rust_and_in_lean_again() {
        for (c, want) in constants() {
            assert_eq!(constant(&c).map(&mut Words).as_ref(), Ok(&want));
            let again = constant_obj(constant(&c).map(&mut Again).expect("every part"));
            assert_eq!(constant(&again).map(&mut Words), Ok(want), "in Lean again");
        }
    }
}
