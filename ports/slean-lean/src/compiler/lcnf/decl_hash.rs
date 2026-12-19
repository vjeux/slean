//! Port of `Lean.Compiler.LCNF.DeclHash` (`src/Lean/Compiler/LCNF/DeclHash.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API: the structural hashes of LCNF code and declarations
//! (`hashCode`, `hashAlt`, the derived `Hashable` instances of `DeclValue`, `Signature`, `Decl`).

use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, CasesApi as _, Code, CodeView, Decl, DeclApi as _, DeclValue, DeclValueView,
    FunDeclApi as _, LetDeclApi as _, Param, ParamApi as _, Signature, SignatureApi as _,
};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::prelude::*;
use slean_base::hash::mix_hash;

lean_obj::import! {
    fn fvar_id_hash(f: &FVarId) -> u64 = "l_Lean_instHashableFVarId_hash";
    fn arg_hash(pu: u8, a: &Arg) -> u64 = "l_Lean_Compiler_LCNF_instHashableArg_hash";
    fn let_value_hash(pu: u8, v: &lean_types::lean::compiler::lcnf::basic::LetValue) -> u64 =
        "l_Lean_Compiler_LCNF_instHashableLetValue_hash";
    fn ctor_info_hash(i: &lean_types::lean::compiler::lcnf::basic::CtorInfo) -> u64 = "l_Lean_Compiler_LCNF_instHashableCtorInfo_hash";
    fn extern_attr_data_hash(d: &lean_types::lean::compiler::extern_attr::ExternAttrData) -> u64 = "l_Lean_instHashableExternAttrData_hash";
    fn inline_attribute_kind_hash(k: u8) -> u64 = "l_Lean_Compiler_instHashableInlineAttributeKind_hash";
    fn uint64_of_big_nat(n: &Nat) -> u64 = "lean_uint64_of_big_nat";
}

fn expr_hash(e: &Expr) -> u64 {
    crate::data::vocab::expr::hash(e)
}

/// `hash n` for a `Name`: its cached hash (1723 for `.anonymous`).
fn name_hash(n: &Name) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(
        lean_obj::Value::as_obj(n),
    )
}

/// `hash n` for a `Nat`: `UInt64.ofNat n`.
fn nat_hash(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => uint64_of_big_nat(n),
    }
}

/// `hash b` for a `Bool`.
fn bool_hash(b: bool) -> u64 {
    if b { 11 } else { 13 }
}

/// `hash p` for a `Param`: `mixHash (hash p.fvarId) (hash p.type)`.
fn param_hash(p: &Param) -> u64 {
    mix_hash(fvar_id_hash(p.fvar_id()), expr_hash(p.r#type()))
}

/// `hashParams ps` (the `Array` instance: `foldl mixHash` from 7).
pub fn hash_params(ps: &LArray<Param>) -> u64 {
    ps.iter().fold(7, |r, p| mix_hash(r, param_hash(p)))
}

fn args_hash(pu: u8, args: &LArray<Arg>) -> u64 {
    args.iter().fold(7, |r, a| mix_hash(r, arg_hash(pu, a)))
}

/// `hashAlt alt`.
pub fn hash_alt(pu: u8, alt: &Alt) -> u64 {
    match alt.view() {
        AltView::Alt {
            ctor_name,
            params,
            code,
            ..
        } => mix_hash(
            mix_hash(name_hash(ctor_name), hash_params(params)),
            hash_code(pu, code),
        ),
        AltView::Default { code } => hash_code(pu, code),
        AltView::CtorAlt { info, code, .. } => mix_hash(ctor_info_hash(info), hash_code(pu, code)),
    }
}

/// `hashAlts alts`.
pub fn hash_alts(pu: u8, alts: &LArray<Alt>) -> u64 {
    alts.iter().fold(7, |r, a| mix_hash(r, hash_alt(pu, a)))
}

/// `hashCode code`.
pub fn hash_code(pu: u8, code: &Code) -> u64 {
    match code.view() {
        CodeView::Let { decl, k } => mix_hash(
            mix_hash(fvar_id_hash(decl.fvar_id()), expr_hash(decl.r#type())),
            mix_hash(let_value_hash(pu, decl.value()), hash_code(pu, k)),
        ),
        CodeView::Fun { decl, k, .. } | CodeView::Jp { decl, k } => mix_hash(
            mix_hash(
                mix_hash(fvar_id_hash(decl.fvar_id()), expr_hash(decl.r#type())),
                mix_hash(hash_code(pu, decl.value()), hash_code(pu, k)),
            ),
            hash_params(decl.params()),
        ),
        CodeView::Return { fvar_id } => fvar_id_hash(fvar_id),
        CodeView::Unreach { r#type } => expr_hash(r#type),
        CodeView::Jmp { fvar_id, args } => mix_hash(fvar_id_hash(fvar_id), args_hash(pu, args)),
        CodeView::Cases { cases } => mix_hash(
            mix_hash(fvar_id_hash(cases.discr()), expr_hash(cases.result_type())),
            hash_alts(pu, cases.alts()),
        ),
        CodeView::Sset {
            fvar_id,
            i,
            offset,
            y,
            ty,
            k,
            ..
        } => mix_hash(
            mix_hash(fvar_id_hash(fvar_id), nat_hash(i)),
            mix_hash(
                mix_hash(nat_hash(offset), fvar_id_hash(y)),
                mix_hash(expr_hash(ty), hash_code(pu, k)),
            ),
        ),
        CodeView::Oset {
            fvar_id, i, y, k, ..
        } => mix_hash(
            mix_hash(fvar_id_hash(fvar_id), nat_hash(i)),
            mix_hash(arg_hash(pu, y), hash_code(pu, k)),
        ),
        CodeView::Uset {
            fvar_id, i, y, k, ..
        } => mix_hash(
            mix_hash(fvar_id_hash(fvar_id), nat_hash(i)),
            mix_hash(fvar_id_hash(y), hash_code(pu, k)),
        ),
        CodeView::SetTag {
            fvar_id, cidx, k, ..
        } => mix_hash(
            fvar_id_hash(fvar_id),
            mix_hash(nat_hash(cidx), hash_code(pu, k)),
        ),
        CodeView::Inc {
            fvar_id,
            n,
            check,
            persistent,
            k,
            ..
        } => mix_hash(
            mix_hash(fvar_id_hash(fvar_id), nat_hash(n)),
            mix_hash(
                mix_hash(bool_hash(persistent), bool_hash(check)),
                hash_code(pu, k),
            ),
        ),
        CodeView::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
            k,
            ..
        } => {
            let objs = match objs_q.get() {
                None => 11,
                Some(o) => mix_hash(nat_hash(o), 13),
            };
            mix_hash(
                mix_hash(fvar_id_hash(fvar_id), nat_hash(n)),
                mix_hash(
                    mix_hash(bool_hash(persistent), bool_hash(check)),
                    mix_hash(objs, hash_code(pu, k)),
                ),
            )
        }
        CodeView::Del { fvar_id, k, .. } => mix_hash(fvar_id_hash(fvar_id), hash_code(pu, k)),
    }
}

/// The derived `hash` of a `DeclValue`.
pub fn decl_value_hash(pu: u8, v: &DeclValue) -> u64 {
    match v.view() {
        DeclValueView::Code { code } => mix_hash(0, hash_code(pu, code)),
        DeclValueView::Extern { extern_attr_data } => {
            mix_hash(1, extern_attr_data_hash(extern_attr_data))
        }
    }
}

/// The derived `hash` of a `Signature`.
pub fn signature_hash(s: &Signature) -> u64 {
    let lp = s
        .level_params()
        .iter()
        .fold(7, |r, n| mix_hash(r, name_hash(n)));
    let h = mix_hash(0, name_hash(s.name()));
    let h = mix_hash(h, lp);
    let h = mix_hash(h, expr_hash(s.r#type()));
    let h = mix_hash(h, hash_params(s.params()));
    mix_hash(h, bool_hash(s.safe()))
}

/// The derived `hash` of a `Decl`.
pub fn decl_hash(pu: u8, d: &Decl) -> u64 {
    let h = mix_hash(0, signature_hash(d.to_signature()));
    let h = mix_hash(h, decl_value_hash(pu, d.value()));
    let h = mix_hash(h, bool_hash(d.recursive()));
    let inline = match d.inline_attr_q().get() {
        None => 11,
        Some(k) => mix_hash(inline_attribute_kind_hash(k.get() as u8), 13),
    };
    mix_hash(h, inline)
}

/// Port entries of `Lean.Compiler.LCNF.DeclHash`.
pub mod entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::Purity;

    /// `hashParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.hashParams", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn hash_params(_pu: Purity, ps: &LArray<Param>) -> u64 {
        super::hash_params(ps)
    }
    /// `hashCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.hashCode", boxed, repr(x0 = u8))]
    pub fn hash_code(pu: Purity, code: &Code) -> u64 {
        super::hash_code(pu as u8, code)
    }
    /// `hashAlt`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.hashAlt", boxed, repr(x0 = u8))]
    pub fn hash_alt(pu: Purity, alt: &Alt) -> u64 {
        super::hash_alt(pu as u8, alt)
    }
    /// `hashAlts`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.hashAlts", boxed, repr(x0 = u8))]
    pub fn hash_alts(pu: Purity, alts: &LArray<Alt>) -> u64 {
        super::hash_alts(pu as u8, alts)
    }
    /// `instHashableDeclValue.hash`.
    pub fn decl_value_hash(pu: Purity, v: &DeclValue) -> u64 {
        super::decl_value_hash(pu as u8, v)
    }
    /// `instHashableSignature.hash`.
    pub fn signature_hash(_pu: Purity, s: &Signature) -> u64 {
        super::signature_hash(s)
    }
    /// `instHashableDecl.hash`.
    pub fn decl_hash(pu: Purity, d: &Decl) -> u64 {
        super::decl_hash(pu as u8, d)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "decl_hash/derived.rs"]
pub mod derived;
