//! Lean v4.36.0's `src/Lean/Meta/NatInstTesters.lean` and `IntInstTesters.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), for both forms of a term (spec 027 FR66): whether an instance is the one that Lean's own
//! library declares for `Nat` or `Int`.

use crate::form::{MetaForm, match_expr};
use crate::{ArenaCtx, Checker, R};
use slean_base::names::NameLit;
use slean_term::ExprId;
use slean_term::form::{Form, LevelView, View};

/// An instance that Lean's library declares: a constant, and what it's applied to.
#[derive(PartialEq, Eq, Hash)]
pub struct LibInst {
    name: NameLit,
    args: &'static [Arg],
}

/// What a [`LibInst`] is applied to.
#[derive(PartialEq, Eq, Hash)]
enum Arg {
    /// A type. The testers don't look at it.
    Type(NameLit),
    /// Another instance.
    Inst(&'static LibInst),
    /// A number, any (`instOfNatNat n`).
    Number,
}

impl LibInst {
    const fn new(name: NameLit, args: &'static [Arg]) -> LibInst {
        LibInst { name, args }
    }

    /// How many instances it is, one inside the other: `instHAdd` and in it `instAddNat`.
    pub(crate) fn depth(&self) -> u64 {
        let inner = |a: &Arg| match a {
            Arg::Inst(i) => i.depth(),
            Arg::Type(_) | Arg::Number => 0,
        };
        1 + self.args.iter().map(inner).sum::<u64>()
    }

    /// The instance as a term (`Nat.mkInstAdd`, …), where it's the same for all numbers.
    pub fn term<F: Form>(&self, f: &mut F) -> F::Expr {
        let (mut args, mut levels) = (Vec::new(), Vec::new());
        for a in self.args {
            args.push(match a {
                Arg::Type(t) => {
                    levels.push(f.mk_level(LevelView::Zero));
                    f.known_const(*t)
                }
                Arg::Inst(i) => i.term(f),
                Arg::Number => unreachable!("one instance for each number"),
            });
        }
        if args.is_empty() {
            return f.known_const(self.name);
        }
        let (c, us) = (f.known(self.name), f.mk_levels(&levels));
        let c = f.mk(View::Const(c, us));
        f.mk_apps(c, &args)
    }
}

/// `Structural.isInst… e`: whether `e` is `inst`, as the library writes it.
pub fn is_inst<F: MetaForm>(f: &mut F, inst: &LibInst, e: F::Expr) -> bool {
    let Some((_, args)) = match_expr(f, e, inst.name, inst.args.len(), true) else {
        return false;
    };
    inst.args.iter().zip(args).all(|(a, e)| match a {
        Arg::Inst(i) => is_inst(f, i, e),
        Arg::Type(_) | Arg::Number => true,
    })
}

/// `DefEq.isInst… e`: [`is_inst`], or `isDefEqI` says that `e` is `inst`.
pub(crate) fn is_inst_up_to<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    inst: &LibInst,
    e: ExprId,
) -> R<bool> {
    if is_inst(chk, inst, e) {
        return Ok(true);
    }
    let inst = inst.term(chk);
    crate::rules::is_def_eq_i(chk, e, inst)
}

/// The instances for `Nat`.
#[allow(missing_docs)] // (each has the name of what it is an instance of)
pub mod nat {
    use super::Arg::{Inst, Number, Type};
    use super::LibInst;
    use slean_base::name;

    pub const ADD: LibInst = LibInst::new(name!("instAddNat"), &[]);
    pub const SUB: LibInst = LibInst::new(name!("instSubNat"), &[]);
    pub const MUL: LibInst = LibInst::new(name!("instMulNat"), &[]);
    pub const DIV: LibInst = LibInst::new(name!("Nat.instDiv"), &[]);
    pub const MOD: LibInst = LibInst::new(name!("Nat.instMod"), &[]);
    pub const DVD: LibInst = LibInst::new(name!("Nat.instDvd"), &[]);
    pub const LE: LibInst = LibInst::new(name!("instLENat"), &[]);
    pub const LT: LibInst = LibInst::new(name!("instLTNat"), &[]);
    pub const NAT_POW: LibInst = LibInst::new(name!("instNatPowNat"), &[]);
    pub const OF_NAT: LibInst = LibInst::new(name!("instOfNatNat"), &[Number]);
    pub const HADD: LibInst = LibInst::new(name!("instHAdd"), &[Type(name!("Nat")), Inst(&ADD)]);
    pub const HSUB: LibInst = LibInst::new(name!("instHSub"), &[Type(name!("Nat")), Inst(&SUB)]);
    pub const HMUL: LibInst = LibInst::new(name!("instHMul"), &[Type(name!("Nat")), Inst(&MUL)]);
    pub const HDIV: LibInst = LibInst::new(name!("instHDiv"), &[Type(name!("Nat")), Inst(&DIV)]);
    pub const HMOD: LibInst = LibInst::new(name!("instHMod"), &[Type(name!("Nat")), Inst(&MOD)]);
    pub const POW: LibInst =
        LibInst::new(name!("instPowNat"), &[Type(name!("Nat")), Inst(&NAT_POW)]);
    pub const HPOW: LibInst = LibInst::new(
        name!("instHPow"),
        &[Type(name!("Nat")), Type(name!("Nat")), Inst(&POW)],
    );
}

/// The instances for `Int`.
#[allow(missing_docs)] // (the same)
pub mod int {
    use super::Arg::{Inst, Number, Type};
    use super::LibInst;
    use slean_base::name;

    pub const NEG: LibInst = LibInst::new(name!("Int.instNegInt"), &[]);
    pub const ADD: LibInst = LibInst::new(name!("Int.instAdd"), &[]);
    pub const SUB: LibInst = LibInst::new(name!("Int.instSub"), &[]);
    pub const MUL: LibInst = LibInst::new(name!("Int.instMul"), &[]);
    pub const DIV: LibInst = LibInst::new(name!("Int.instDiv"), &[]);
    pub const MOD: LibInst = LibInst::new(name!("Int.instMod"), &[]);
    pub const DVD: LibInst = LibInst::new(name!("Int.instDvd"), &[]);
    pub const LE: LibInst = LibInst::new(name!("Int.instLEInt"), &[]);
    pub const LT: LibInst = LibInst::new(name!("Int.instLTInt"), &[]);
    pub const NAT_POW: LibInst = LibInst::new(name!("Int.instNatPow"), &[]);
    pub const NAT_CAST: LibInst = LibInst::new(name!("instNatCastInt"), &[]);
    pub const OF_NAT: LibInst = LibInst::new(name!("instOfNat"), &[Number]);
    pub const HADD: LibInst = LibInst::new(name!("instHAdd"), &[Type(name!("Int")), Inst(&ADD)]);
    pub const HSUB: LibInst = LibInst::new(name!("instHSub"), &[Type(name!("Int")), Inst(&SUB)]);
    pub const HMUL: LibInst = LibInst::new(name!("instHMul"), &[Type(name!("Int")), Inst(&MUL)]);
    pub const HDIV: LibInst = LibInst::new(name!("instHDiv"), &[Type(name!("Int")), Inst(&DIV)]);
    pub const HMOD: LibInst = LibInst::new(name!("instHMod"), &[Type(name!("Int")), Inst(&MOD)]);
    pub const POW: LibInst =
        LibInst::new(name!("instPowNat"), &[Type(name!("Int")), Inst(&NAT_POW)]);
    pub const HPOW: LibInst = LibInst::new(
        name!("instHPow"),
        &[Type(name!("Int")), Type(name!("Nat")), Inst(&POW)],
    );
}
