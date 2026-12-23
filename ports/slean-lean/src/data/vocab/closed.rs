//! Lean's closed terms in the vocabulary ports (the constants, names and strings Lean/Expr.lean,
//! Lean/Declaration.lean and the recognizers build from literals): each built once, outside the
//! heartbeat budget (`lean_obj::LeanLazy`), and returned shared on every call, as Lean's compiled
//! code shares its closed terms (spec 002 FR16). One static per distinct term, as Lean's
//! closed-term cache shares identical terms across definitions.

use lean_obj::{LString, LeanLazy};
use lean_types::List;
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::prelude::*;

macro_rules! strings {
    ($($id:ident = $s:literal;)*) => {$(
        pub static $id: LeanLazy<LString> = LeanLazy::new(|| LString::new($s));
    )*};
}
macro_rules! consts {
    ($($id:ident = $n:ident;)*) => {$(
        pub static $id: LeanLazy<Expr> =
            LeanLazy::new(|| Expr::r#const($n.get().clone(), List::nil()));
    )*};
}

names! {
    NAT = "Nat";
    STRING = "String";
    UNIT = "Unit";
    pub(crate) UNDERSCORE = "_";
    INST_OF_NAT_NAT = "instOfNatNat";
    pub(crate) OF_NAT_OF_NAT = "OfNat.ofNat";
    pub(crate) CHAR_OF_NAT = "Char.ofNat";
    DECIDABLE_IS_TRUE = "Decidable.isTrue";
    DECIDABLE_IS_FALSE = "Decidable.isFalse";
    pub(crate) OUT_PARAM = "outParam";
    pub(crate) SEMI_OUT_PARAM = "semiOutParam";
    pub(crate) OPT_PARAM = "optParam";
    pub(crate) AUTO_PARAM = "autoParam";
    pub(crate) FALSE = "False";
    pub(crate) TRUE = "True";
    pub(crate) BOOL_FALSE = "Bool.false";
    pub(crate) BOOL_TRUE = "Bool.true";
    pub(crate) NEG_NEG = "Neg.neg";
    pub(crate) INACCESSIBLE = "_inaccessible";
    pub(crate) PAT_WITH_REF = "_patWithRef";
    pub(crate) LHS_GOAL = "_lhsGoal";
    pub(crate) EQ = "Eq";
    pub(crate) NE = "Ne";
    pub(crate) IFF = "Iff";
    pub(crate) NOT = "Not";
    OR = "Or";
    pub(crate) AND = "And";
    pub(crate) HEQ = "HEq";
    pub(crate) NAT_ADD = "Nat.add";
    pub(crate) ITE = "ite";
    pub(crate) DITE = "dite";
    pub(crate) LIST_NIL = "List.nil";
    pub(crate) LIST_CONS = "List.cons";
    pub(crate) LIST_TO_ARRAY = "List.toArray";
    pub(crate) PROD = "Prod";
    pub(crate) SORRY_AX = "sorryAx";
    pub(crate) QUOT = "Quot";
    CLASSICAL_EM = "Classical.em";
    NAT_SUCC = "Nat.succ";
    INT = "Int";
    pub(crate) PP_EXPLICIT = "pp.explicit";
    pub(crate) PP_UNIVERSES = "pp.universes";
    pub(crate) PP_PI_BINDER_TYPES = "pp.piBinderTypes";
    pub(crate) PP_FUN_BINDER_TYPES = "pp.funBinderTypes";
    pub(crate) PP_NUMERIC_TYPES = "pp.numericTypes";
}

strings! {
    REC = "rec";
    BVAR = "bvar";
    FVAR = "fvar";
    MVAR = "mvar";
    SORT = "sort";
    CONST = "const";
    APP = "app";
    LAM = "lam";
    FORALL_E = "forallE";
    LET_E = "letE";
    LIT = "lit";
    MDATA = "mdata";
    PROJ = "proj";
}

consts! {
    C_NAT = NAT;
    C_STRING = STRING;
    C_UNIT = UNIT;
    C_INST_OF_NAT_NAT = INST_OF_NAT_NAT;
    C_DECIDABLE_IS_TRUE = DECIDABLE_IS_TRUE;
    C_DECIDABLE_IS_FALSE = DECIDABLE_IS_FALSE;
    C_TRUE = TRUE;
    C_NOT = NOT;
    C_OR = OR;
    C_AND = AND;
    C_IFF = IFF;
    C_CLASSICAL_EM = CLASSICAL_EM;
    C_NAT_SUCC = NAT_SUCC;
    C_INT = INT;
}

/// `Level.one` (`succ zero`).
pub static LEVEL_ONE: LeanLazy<Level> = LeanLazy::new(|| Level::succ(Level::zero()));
/// `mkConst ``OfNat.ofNat [Level.zero]`.
pub static C_OF_NAT_OF_NAT_0: LeanLazy<Expr> = LeanLazy::new(|| {
    Expr::r#const(
        OF_NAT_OF_NAT.get().clone(),
        List::from_vec(vec![Level::zero()]),
    )
});
