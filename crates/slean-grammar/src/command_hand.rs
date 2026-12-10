//! Port of `Lean.Parser.Command.InternalSyntax.endLocalScopeSyntax` (Lean v4.36.0's
//! `src/Lean/Parser/Command.lean`, Copyright Microsoft Corporation, Apache 2.0) on lean-obj's
//! safe API.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::prelude::*;

/// `endLocalScopeSyntax depth`: `Unhygienic.run `(end_local_scope $(Syntax.mkNumLit (toString
/// depth)))`, whose reference is `missing` (so every info is `none`).
pub fn end_local_scope_syntax(depth: &Nat) -> Syntax {
    let kind = [
        "Lean",
        "Parser",
        "Command",
        "InternalSyntax",
        "end_local_scope",
    ]
    .iter()
    .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    let atom = Syntax::atom(SourceInfo::none(), LString::new("end_local_scope"));
    let digits = lean_calls::init::data::repr::repr_fast(depth.clone());
    // `TSyntax numLitKind` is its syntax at runtime
    let num = Syntax::from_obj(lean_obj::Value::into_obj(
        lean_calls::init::meta::defs::mk_num_lit(digits, SourceInfo::none()),
    ));
    Syntax::node(SourceInfo::none(), kind, LArray::from_vec(vec![atom, num]))
}

/// Port entry of `endLocalScopeSyntax`.
pub fn end_local_scope_syntax_entry(depth: Nat) -> lean_types::init::prelude::TSyntax {
    lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(end_local_scope_syntax(
        &depth,
    )))
}

// Constants of `src/Lean/Parser/Term.lean` built from their definitions (spec 002 FR16).

/// `Term.identProjKind`: `` `Lean.Parser.Term.identProj ``.
pub fn ident_proj_kind() -> Name {
    ["Lean", "Parser", "Term", "identProj"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    pap fn coe_lean_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Parser_Term_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___boxed" / 1;
    pap fn coe_lean_1_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Parser_Term_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean__1___lam__0___boxed" / 1;
}

/// The identity coercion `coe stx := ⟨stx.raw⟩` of `matchAltExpr`/`matchExprAltExpr`, one closed
/// term for both instances, as Lean's closed-term cache shares it.
static COE_LEAN: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(coe_lean_lam_pap()));

/// `Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean` (`matchAltExpr` to `matchAlt`).
pub fn inst_coe_tsyntax_lean() -> lean_obj::Obj {
    COE_LEAN.get().clone()
}
/// `Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_1` (`bracketedBinderF` to
/// `bracketedBinder`: `coe s := ⟨s⟩`).
pub fn inst_coe_tsyntax_lean_1() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_lean_1_lam_pap())
}
/// `Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_2` (`matchExprAltExpr` to `matchExprAlt`).
pub fn inst_coe_tsyntax_lean_2() -> lean_obj::Obj {
    COE_LEAN.get().clone()
}

/// The coercions' lambdas: the syntax itself.
pub fn coe_tsyntax_lam_0(stx: &lean_obj::Obj) -> lean_obj::Obj {
    stx.clone()
}
/// The `bracketedBinderF` coercion's lambda: the syntax itself (its own entry: one exported
/// function per declaration).
pub fn coe_tsyntax_1_lam_0(stx: &lean_obj::Obj) -> lean_obj::Obj {
    stx.clone()
}

// The `scoped syntax` declarations' descriptions (spec 002 FR16): what `syntax (name := k) … : cat`
// elaborates to.

fn dotted(n: &str) -> Name {
    n.split('.')
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `Command.InternalSyntax.end_local_scope`: `scoped syntax (name := end_local_scope)
/// "end_local_scope" num : command` (`leadPrec`).
pub fn end_local_scope_descr() -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{ParserDescr, ParserDescrApi};
    ParserDescr::node(
        dotted("Lean.Parser.Command.InternalSyntax.end_local_scope"),
        lean_obj::Nat::from_u64(1022),
        ParserDescr::binary(
            dotted("andthen"),
            ParserDescr::symbol(LString::new("end_local_scope")),
            ParserDescr::r#const(dotted("num")),
        ),
    )
}

/// `Term.InternalSyntax.doSkip`: `scoped syntax (name := doSkip) "skip" : doElem` (`maxPrec`).
pub fn do_skip_descr() -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{ParserDescr, ParserDescrApi};
    ParserDescr::node(
        dotted("Lean.Parser.Term.InternalSyntax.doSkip"),
        lean_obj::Nat::from_u64(1024),
        ParserDescr::symbol(LString::new("skip")),
    )
}
