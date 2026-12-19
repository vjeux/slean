//! The parser descriptors of `Lake/Build/Data.lean`'s `scoped macro`s (spec 002 FR16): the
//! `syntax` of `data_type`, `builtin_facet`, `facet_data`, `package_data`, `module_data`,
//! `library_data` and `custom_data`. A `ParserDescr` is plain data: `const n` (0), `unary n p`
//! (1), `binary n p q` (2), `node kind prec p` (3), `symbol s` (5), `cat n rbp` (7); a sequence
//! is a left-nested `andthen`.

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};

fn name(parts: &[&str]) -> Obj {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
        .into_obj()
}

fn pconst(n: &str) -> Obj {
    Obj::new_ctor(0, [name(&[n])], 0).finish()
}

fn unary(n: &str, p: Obj) -> Obj {
    Obj::new_ctor(1, [name(&[n]), p], 0).finish()
}

fn binary(n: &str, p: Obj, q: Obj) -> Obj {
    Obj::new_ctor(2, [name(&[n]), p, q], 0).finish()
}

fn node(kind: &str, prec: u64, p: Obj) -> Obj {
    Obj::new_ctor(
        3,
        [name(&["Lake", kind]), Nat::from_u64(prec).into_obj(), p],
        0,
    )
    .finish()
}

fn symbol(s: &str) -> Obj {
    Obj::new_ctor(5, [LString::new(s).into_obj()], 0).finish()
}

fn cat(n: &str, rbp: u64) -> Obj {
    Obj::new_ctor(7, [name(&[n]), Nat::from_u64(rbp).into_obj()], 0).finish()
}

/// `p₁ p₂ … pₙ`: `andthen` nested to the left.
fn seq(ps: Vec<Obj>) -> Obj {
    let mut it = ps.into_iter();
    let first = it.next().expect("a nonempty sequence");
    it.fold(first, |acc, p| binary("andthen", acc, p))
}

fn doc() -> Obj {
    unary("optional", pconst("docComment"))
}

fn ident() -> Obj {
    pconst("ident")
}

fn term() -> Obj {
    cat("term", 0)
}

/// `(docComment)? <kw> ident " : " term`.
fn kw_ident_term(kind: &str, kw: &str) -> Obj {
    node(
        kind,
        1022,
        seq(vec![doc(), symbol(kw), ident(), symbol(" : "), term()]),
    )
}

/// `(docComment)? <kw> ident ident " : " term`.
fn kw_ident_ident_term(kind: &str, kw: &str) -> Obj {
    node(
        kind,
        1022,
        seq(vec![
            doc(),
            symbol(kw),
            ident(),
            ident(),
            symbol(" : "),
            term(),
        ]),
    )
}

/// `Lake.dataTypeDecl`: `(docComment)? "data_type " ident " : " term`.
#[lean_obj::lean_export("Lake.dataTypeDecl", module = "Lake.Build.Data")]
pub fn data_type_decl() -> Obj {
    kw_ident_term("dataTypeDecl", "data_type ")
}

/// `Lake.builtinFacetCommand`: `(docComment)? "builtin_facet " (atomic(group(ident " @ ")))?
/// ident " : " ident " => " term`.
#[lean_obj::lean_export("Lake.builtinFacetCommand", module = "Lake.Build.Data")]
pub fn builtin_facet_command() -> Obj {
    let id_at = unary(
        "optional",
        unary("atomic", unary("group", seq(vec![ident(), symbol(" @ ")]))),
    );
    let p = seq(vec![
        doc(),
        symbol("builtin_facet "),
        id_at,
        ident(),
        symbol(" : "),
        ident(),
        symbol(" => "),
        term(),
    ]);
    node("builtinFacetCommand", 1022, p)
}

/// `Lake.facetDataDecl`: `(docComment)? "facet_data " ident ident " : " term`.
#[lean_obj::lean_export("Lake.facetDataDecl", module = "Lake.Build.Data")]
pub fn facet_data_decl() -> Obj {
    kw_ident_ident_term("facetDataDecl", "facet_data ")
}

/// `Lake.packageDataDecl`: `(docComment)? "package_data " ident " : " term`.
#[lean_obj::lean_export("Lake.packageDataDecl", module = "Lake.Build.Data")]
pub fn package_data_decl() -> Obj {
    kw_ident_term("packageDataDecl", "package_data ")
}

/// `Lake.moduleDataDecl`: `(docComment)? "module_data " ident " : " term`.
#[lean_obj::lean_export("Lake.moduleDataDecl", module = "Lake.Build.Data")]
pub fn module_data_decl() -> Obj {
    kw_ident_term("moduleDataDecl", "module_data ")
}

/// `Lake.libraryDataDecl`: `(docComment)? "library_data " ident " : " term`.
#[lean_obj::lean_export("Lake.libraryDataDecl", module = "Lake.Build.Data")]
pub fn library_data_decl() -> Obj {
    kw_ident_term("libraryDataDecl", "library_data ")
}

/// `Lake.customDataDecl`: `(docComment)? "custom_data " ident ident " : " term`.
#[lean_obj::lean_export("Lake.customDataDecl", module = "Lake.Build.Data")]
pub fn custom_data_decl() -> Obj {
    kw_ident_ident_term("customDataDecl", "custom_data ")
}
