//! Port of `Lean.Compiler.LCNF.Simp.ConstantFold` (`src/Lean/Compiler/LCNF/Simp/ConstantFold.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: compile-time evaluation of literal
//! arithmetic, comparisons, conversions, string, hash, task and array-literal operations.
//!
//! `foldConstants` looks the called constant up in `folderExt`'s map like Lean's. A builtin folder
//! (the map entry is the builtin table's own closure) runs as Rust below; a folder registered by
//! `registerFolder` runs as its Lean closure.

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, CodeDecl, LetDecl, LetDeclApi as _, LetValue, LetValueView, LitValue,
    LitValueView, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::level::Level;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    fn nat_big_div(a: &Nat, b: &Nat) -> Nat = "lean_nat_big_div";
    fn nat_big_mod(a: &Nat, b: &Nat) -> Nat = "lean_nat_big_mod";
    fn nat_big_land(a: &Nat, b: &Nat) -> Nat = "lean_nat_big_land";
    fn nat_big_lor(a: &Nat, b: &Nat) -> Nat = "lean_nat_big_lor";
    fn nat_big_xor(a: &Nat, b: &Nat) -> Nat = "lean_nat_big_xor";
    fn nat_big_shiftr(a: &Nat, b: &Nat) -> Nat = "lean_nat_big_shiftr";
    fn uint64_mix_hash(a: u64, b: u64) -> u64 = "lean_uint64_mix_hash";
    /// `PersistentEnvExtension.getState` (its type arguments erased).
    fn persistent_get_state(inst: Obj, ext: &Obj, env: lean_types::lean::environment::LeanEnvironment, async_mode: &Obj, async_decl: Obj, gen_recorded: u8) -> Obj =
        "l_Lean_PersistentEnvExtension_getState___redArg";
}

lean_obj::global! {
    /// `builtinFolders : SMap Name Folder`.
    pub static BUILTIN_FOLDERS: Obj = "l_Lean_Compiler_LCNF_Simp_ConstantFold_builtinFolders";
    /// `folderExt : PersistentEnvExtension FolderOleanEntry FolderEntry (List FolderEntry × SMap
    /// Name Folder)` (registered at startup).
    pub static FOLDER_EXT: Obj = "l_Lean_Compiler_LCNF_Simp_ConstantFold_folderExt";
}

/// `getFolders : CoreM (SMap Name Folder)`: `return folderExt.getState (← getEnv) |>.2`, with the
/// getter's source defaults (`asyncMode := ext.toEnvExtension.asyncMode`, `asyncDecl :=
/// .anonymous`, `genRecorded := false`).
fn get_folders(m: &mut lean_types::monad::CoreM<'_>) -> Res<Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_containers::smap::SMapExt;
    use lean_obj::Value as _;
    use lean_types::lean::data::s_map::SMap;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use lean_types::{Prod, ProdApi as _};
    // `Inhabited (List FolderEntry × SMap Name Folder)`: `([], {})`, for the getter's panic path:
    // a closed term in Lean, built once here (an empty `SMap` is three allocations, and every
    // simp step's constant folding reads the folders)
    static DEFAULT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        Prod::<Obj, Obj>::new(Obj::boxed(0), SMap::<Name, Obj>::empty().into_obj()).into_obj()
    });
    let ext = FOLDER_EXT.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone()
        .into_obj();
    let st = persistent_get_state(DEFAULT.get().clone(), ext, m.env(), &mode, Obj::boxed(0), 0);
    Ok(Prod::<Obj, Obj>::from_obj(st).snd().clone())
}

// ---------------------------------------------------------------------------------------------
// Nat arithmetic with Lean's semantics

fn small2(a: &Nat, b: &Nat) -> Option<(u64, u64)> {
    Some((a.to_u64()?, b.to_u64()?))
}

fn nat_div(a: &Nat, b: &Nat) -> Nat {
    match small2(a, b) {
        Some((x, y)) => Nat::from_u64(if y == 0 { 0 } else { x / y }),
        None => nat_big_div(a, b),
    }
}

fn nat_mod(a: &Nat, b: &Nat) -> Nat {
    match small2(a, b) {
        Some((x, y)) => Nat::from_u64(if y == 0 { x } else { x % y }),
        None => nat_big_mod(a, b),
    }
}

fn nat_land(a: &Nat, b: &Nat) -> Nat {
    match small2(a, b) {
        Some((x, y)) => Nat::from_u64(x & y),
        None => nat_big_land(a, b),
    }
}

fn nat_lor(a: &Nat, b: &Nat) -> Nat {
    match small2(a, b) {
        Some((x, y)) => Nat::from_u64(x | y),
        None => nat_big_lor(a, b),
    }
}

fn nat_xor(a: &Nat, b: &Nat) -> Nat {
    match small2(a, b) {
        Some((x, y)) => Nat::from_u64(x ^ y),
        None => nat_big_xor(a, b),
    }
}

fn nat_shiftr(a: &Nat, b: &Nat) -> Nat {
    match small2(a, b) {
        Some((x, y)) => Nat::from_u64(if y >= 64 { 0 } else { x >> y }),
        None => nat_big_shiftr(a, b),
    }
}

lean_obj::import! {
    /// `Nat.shiftLeft` (`@[extern "lean_nat_shiftl"]`, both arguments borrowed).
    fn lean_nat_shiftl_c(a: &Nat, b: &Nat) -> Nat = "lean_nat_shiftl";
}

fn nat_shiftl(a: &Nat, b: &Nat) -> Nat {
    slean_rt_std::nat::shiftl(a, b)
}

fn nat_pow(a: &Nat, b: &Nat) -> Nat {
    slean_rt_std::nat::pow(a, b)
}

fn nat_log2(a: &Nat) -> Nat {
    slean_rt_std::nat::log2(a)
}

/// `Nat.nextPowerOfTwo n`: the least power of two `≥ n` (1 for 0).
fn nat_next_power_of_two(n: &Nat) -> Nat {
    let mut p = Nat::small(1);
    while p < *n {
        p = p.mul(&Nat::small(2));
    }
    p
}

// ---------------------------------------------------------------------------------------------
// Literals

/// A literal value of one of the types `Literal` has an instance for.
#[derive(Clone, PartialEq)]
enum Lit {
    Nat(Nat),
    Str(String),
    Bool(bool),
    Char(u32),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
}

#[derive(Clone, Copy, PartialEq)]
enum Ty {
    Nat,
    Str,
    Bool,
    Char,
    U8,
    U16,
    U32,
    U64,
}

/// `FolderM`: the auxiliary declarations a folder builds, over `CompilerM`.
struct FolderM<'m, 'a> {
    m: &'m mut CompilerM<'a>,
    aux: Vec<CodeDecl>,
}

fn find_let_value(m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Res<Option<LetValue>> {
    Ok(
        crate::compiler::lcnf::compiler_m_ports::entries::find_let_value_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            fvar_id,
        )?
        .get()
        .cloned(),
    )
}

fn phase_lt_mono(m: &mut CompilerM<'_>) -> Res<bool> {
    // `Phase`: base < mono < impure.
    Ok(
        crate::compiler::lcnf::compiler_m_ports::entries::get_phase(m)?
            == lean_types::lean::compiler::lcnf::compiler_m::Phase::Base,
    )
}

fn get_nat_lit(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<Nat>> {
    Ok(match find_let_value(m, f)? {
        Some(v) => match v.view() {
            LetValueView::Lit { value } => match value.view() {
                LitValueView::Nat { val } => Some(val.clone()),
                _ => None,
            },
            _ => None,
        },
        None => None,
    })
}

/// `Char.isValidCharNat`.
fn is_valid_char(n: u64) -> bool {
    n < 0xd800 || (0xdfff < n && n < 0x110000)
}

/// `Char.ofNat n`: `n` when a valid scalar value, else `'\0'`.
fn char_of_nat(n: &Nat) -> u32 {
    match n.to_u64() {
        Some(v) if is_valid_char(v) => v as u32,
        _ => 0,
    }
}

/// `getLit fvarId` for type `ty`.
fn get_lit(m: &mut CompilerM<'_>, ty: Ty, f: &FVarId) -> Res<Option<Lit>> {
    let Some(v) = find_let_value(m, f)? else {
        return Ok(None);
    };
    Ok(match (ty, v.view()) {
        (Ty::Nat, LetValueView::Lit { value }) => match value.view() {
            LitValueView::Nat { val } => Some(Lit::Nat(val.clone())),
            _ => None,
        },
        (Ty::Str, LetValueView::Lit { value }) => match value.view() {
            LitValueView::Str { val } => Some(Lit::Str(val.as_str().to_string())),
            _ => None,
        },
        (
            Ty::Bool,
            LetValueView::Const {
                decl_name,
                us,
                args,
            },
        ) if us.is_nil() && args.is_empty() => {
            if *decl_name == name(&["Bool", "true"]) {
                Some(Lit::Bool(true))
            } else if *decl_name == name(&["Bool", "false"]) {
                Some(Lit::Bool(false))
            } else {
                None
            }
        }
        // v4.36 (`getCharLit`): a `Char` unwrapped to its `UInt32` is a literal too; earlier versions
        // read only `Char.ofNat n` (`mkNatWrapperInstance`).
        (Ty::Char, LetValueView::Lit { value }) if slean_version::LEAN_MINOR >= 36 => {
            match value.view() {
                LitValueView::Uint32 { val } if is_valid_char(val as u64) => Some(Lit::Char(val)),
                _ => None,
            }
        }
        (
            Ty::Char,
            LetValueView::Const {
                decl_name, args, ..
            },
        ) if *decl_name == name(&["Char", "ofNat"]) && args.len() == 1 => {
            match args.iter().next().unwrap().view() {
                ArgView::Fvar { fvar_id } => {
                    let fid = fvar_id.clone();
                    get_nat_lit(m, &fid)?.map(|n| Lit::Char(char_of_nat(&n)))
                }
                _ => None,
            }
        }
        (Ty::U8, LetValueView::Lit { value }) => match value.view() {
            LitValueView::Uint8 { val } => Some(Lit::U8(val)),
            _ => None,
        },
        (Ty::U16, LetValueView::Lit { value }) => match value.view() {
            LitValueView::Uint16 { val } => Some(Lit::U16(val)),
            _ => None,
        },
        (Ty::U32, LetValueView::Lit { value }) => match value.view() {
            LitValueView::Uint32 { val } => Some(Lit::U32(val)),
            _ => None,
        },
        (Ty::U64, LetValueView::Lit { value }) => match value.view() {
            LitValueView::Uint64 { val } => Some(Lit::U64(val)),
            _ => None,
        },
        _ => None,
    })
}

fn get_usize_lit(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<u64>> {
    Ok(match find_let_value(m, f)? {
        Some(v) => match v.view() {
            LetValueView::Lit { value } => match value.view() {
                LitValueView::Usize { val } => Some(val),
                _ => None,
            },
            _ => None,
        },
        None => None,
    })
}

impl FolderM<'_, '_> {
    /// `mkAuxLetDecl e` (FolderM): the declaration recorded, its variable returned.
    fn mk_aux_let_decl(&mut self, e: LetValue) -> Res<FVarId> {
        let decl = crate::compiler::lcnf::infer_type::mk_aux_let_decl(
            self.m,
            Purity::Pure,
            e,
            name(&["_x"]),
        )?;
        let f = decl.fvar_id().clone();
        self.aux.push(CodeDecl::r#let(decl));
        Ok(f)
    }

    /// `mkLit x`.
    fn mk_lit(&mut self, x: Lit) -> Res<LetValue> {
        Ok(match x {
            Lit::Nat(n) => LetValue::lit(LitValue::nat(n)),
            Lit::Str(s) => LetValue::lit(LitValue::str(LString::new(&s))),
            Lit::Bool(b) => LetValue::r#const(
                name(&["Bool", if b { "true" } else { "false" }]),
                lean_types::List::nil(),
                LArray::new(),
            ),
            Lit::Char(c) => {
                if phase_lt_mono(self.m)? {
                    let nat_id = self.mk_aux_lit(Lit::Nat(Nat::from_u64(c as u64)))?;
                    LetValue::r#const(
                        name(&["Char", "ofNat"]),
                        lean_types::List::nil(),
                        LArray::from_vec(vec![Arg::fvar(nat_id)]),
                    )
                } else {
                    LetValue::lit(LitValue::uint32(c))
                }
            }
            Lit::U8(v) => LetValue::lit(LitValue::uint8(v)),
            Lit::U16(v) => LetValue::lit(LitValue::uint16(v)),
            Lit::U32(v) => LetValue::lit(LitValue::uint32(v)),
            Lit::U64(v) => LetValue::lit(LitValue::uint64(v)),
        })
    }

    /// `mkAuxLit x`.
    fn mk_aux_lit(&mut self, x: Lit) -> Res<FVarId> {
        let lit = self.mk_lit(x)?;
        self.mk_aux_let_decl(lit)
    }
}

fn mk_usize_lit(x: u64) -> LetValue {
    LetValue::lit(LitValue::usize(x))
}

fn fvar_arg(a: &Arg) -> Option<FVarId> {
    match a.view() {
        ArgView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    }
}

/// `#[.fvar a]`.
fn args1(args: &[Arg]) -> Option<FVarId> {
    match args {
        [a] => fvar_arg(a),
        _ => None,
    }
}

/// `#[.fvar a, .fvar b]`.
fn args2(args: &[Arg]) -> Option<(FVarId, FVarId)> {
    match args {
        [a, b] => Some((fvar_arg(a)?, fvar_arg(b)?)),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// Folders

/// A folder: the arguments to the folded constant, the result value or `none`.
#[derive(Clone)]
enum F {
    Unary(Ty, fn(Lit) -> Lit),
    Binary(Ty, Ty, fn(Lit, Lit) -> Lit),
    BinaryDecision(Ty, Ty, fn(&Lit, &Lit) -> bool),
    BinaryUSizeDecision(fn(u64, u64) -> bool, fn(u32, u32) -> bool),
    BinaryUSize(fn(u64, u64) -> u64, fn(u32, u32) -> u32),
    UnaryUSize(fn(u64) -> u64, fn(u32) -> u32),
    UnaryToUSize(Ty, fn(&Lit) -> u64, fn(&Lit) -> u32),
    UnaryOfUSize(fn(u64) -> Lit, fn(u32) -> Lit),
    LeftNeutralUSize(u64, u32),
    RightNeutralUSize(u64, u32),
    LeftAnnihilatorUSize(u64, u32, u64),
    RightAnnihilatorUSize(u64, u32, u64),
    LeftNeutral(Ty, Lit),
    RightNeutral(Ty, Lit),
    LeftAnnihilator(Ty, Lit, Lit),
    RightAnnihilator(Ty, Lit, Lit),
    SameArg(Lit),
    SameArgUSize(u64),
    Idempotent,
    /// `divShift`/`mulRhsShift`/`mulLhsShift` (the shift's name, the operand type, `lhs`).
    Shift(&'static [&'static str], Ty, ShiftKind),
    DivShiftUSize,
    MulRhsShiftUSize,
    MulLhsShiftUSize,
    First(Vec<F>),
    NatPow,
    /// v4.37's `foldNatShiftLeft` (src/Lean/Compiler/LCNF/Simp/ConstantFold.lean): `Nat.shiftLeft`
    /// of two literals, folded only when the shift is below `natShiftLeftThreshold` (65536); the
    /// runtime's `Nat.shiftLeft` aborts on a shift that does not fit in 32 bits.
    NatShiftLeft,
    OfNat(fn(&Nat) -> LitValue),
    OfNatLT(fn(&Nat) -> LitValue),
    CharOfNat,
    ToNat,
    GetObjTagNat,
    NatCtorIdx,
    ArrayLiteral,
    TaskGet,
}

#[derive(Clone, Copy)]
enum ShiftKind {
    Div,
    MulRhs,
    MulLhs,
}

fn left_right_neutral(ty: Ty, n: Lit) -> F {
    F::First(vec![F::LeftNeutral(ty, n.clone()), F::RightNeutral(ty, n)])
}

fn left_right_annihilator(ty: Ty, a: Lit, z: Lit) -> F {
    F::First(vec![
        F::LeftAnnihilator(ty, a.clone(), z.clone()),
        F::RightAnnihilator(ty, a, z),
    ])
}

fn left_right_neutral_usize(n64: u64, n32: u32) -> F {
    F::First(vec![
        F::LeftNeutralUSize(n64, n32),
        F::RightNeutralUSize(n64, n32),
    ])
}

fn left_right_annihilator_usize(a64: u64, a32: u32, z64: u64) -> F {
    F::First(vec![
        F::LeftAnnihilatorUSize(a64, a32, z64),
        F::RightAnnihilatorUSize(a64, a32, z64),
    ])
}

fn mul_shift(shift: &'static [&'static str], ty: Ty) -> F {
    F::First(vec![
        F::Shift(shift, ty, ShiftKind::MulLhs),
        F::Shift(shift, ty, ShiftKind::MulRhs),
    ])
}

fn mul_shift_usize() -> F {
    F::First(vec![F::MulLhsShiftUSize, F::MulRhsShiftUSize])
}

/// `x.log2` and `1 <<< e` per type, for the shift folders.
fn ty_log2(x: &Lit) -> Lit {
    match x {
        Lit::Nat(n) => Lit::Nat(nat_log2(n)),
        Lit::U8(v) => Lit::U8(if *v == 0 {
            0
        } else {
            7 - v.leading_zeros() as u8
        }),
        Lit::U16(v) => Lit::U16(if *v == 0 {
            0
        } else {
            15 - v.leading_zeros() as u16
        }),
        Lit::U32(v) => Lit::U32(if *v == 0 { 0 } else { 31 - v.leading_zeros() }),
        Lit::U64(v) => Lit::U64(if *v == 0 {
            0
        } else {
            63 - v.leading_zeros() as u64
        }),
        other => other.clone(),
    }
}

fn ty_pow2(e: &Lit) -> Lit {
    match e {
        // `Nat.pow 2 e`.
        Lit::Nat(n) => Lit::Nat(nat_pow(&Nat::small(2), n)),
        // `UIntN.shiftLeft 1 e`: the shift taken modulo the width.
        Lit::U8(v) => Lit::U8(1u8.wrapping_shl((*v % 8) as u32)),
        Lit::U16(v) => Lit::U16(1u16.wrapping_shl((*v % 16) as u32)),
        Lit::U32(v) => Lit::U32(1u32.wrapping_shl(*v % 32)),
        Lit::U64(v) => Lit::U64(1u64.wrapping_shl((*v % 64) as u32)),
        other => other.clone(),
    }
}

/// `getUSizePow2Exponent? x`.
fn usize_pow2_exponent(x: u64) -> Option<u64> {
    let e64 = if x == 0 {
        0
    } else {
        63 - x.leading_zeros() as u64
    };
    let x32 = x as u32;
    let e32 = if x32 == 0 {
        0
    } else {
        31 - x32.leading_zeros()
    };
    if 1u64.wrapping_shl((e64 % 64) as u32) == x
        && 1u32.wrapping_shl(e32 % 32) == x32
        && e64 == e32 as u64
    {
        Some(e64)
    } else {
        None
    }
}

fn decidable(phase_lt_mono: bool, b: bool) -> Option<LetValue> {
    if phase_lt_mono {
        let ctor = if b { "isTrue" } else { "isFalse" };
        Some(LetValue::r#const(
            name(&["Decidable", ctor]),
            lean_types::List::nil(),
            LArray::from_vec(vec![Arg::erased(), Arg::erased()]),
        ))
    } else {
        None
    }
}

/// Runs folder `f` on `args`.
fn run(fm: &mut FolderM<'_, '_>, f: &F, args: &[Arg]) -> Res<Option<LetValue>> {
    match f {
        F::Unary(ty, op) => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, *ty, &a)? else {
                return Ok(None);
            };
            Ok(Some(fm.mk_lit(op(x))?))
        }
        F::NatShiftLeft => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, Ty::Nat, &a)? else {
                return Ok(None);
            };
            let Some(y) = get_lit(fm.m, Ty::Nat, &b)? else {
                return Ok(None);
            };
            // `natShiftLeftThreshold`
            if nat(y.clone()) >= Nat::from_u64(65536) {
                return Ok(None);
            }
            Ok(Some(fm.mk_lit(nat_shl_l(x, y))?))
        }
        F::Binary(ta, tb, op) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, *ta, &a)? else {
                return Ok(None);
            };
            let Some(y) = get_lit(fm.m, *tb, &b)? else {
                return Ok(None);
            };
            Ok(Some(fm.mk_lit(op(x, y))?))
        }
        F::BinaryDecision(ta, tb, op) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, *ta, &a)? else {
                return Ok(None);
            };
            let Some(y) = get_lit(fm.m, *tb, &b)? else {
                return Ok(None);
            };
            let r = op(&x, &y);
            if let Some(v) = decidable(phase_lt_mono(fm.m)?, r) {
                return Ok(Some(v));
            }
            Ok(Some(fm.mk_lit(Lit::Bool(r))?))
        }
        F::BinaryUSizeDecision(f64, f32) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_usize_lit(fm.m, &a)? else {
                return Ok(None);
            };
            let Some(y) = get_usize_lit(fm.m, &b)? else {
                return Ok(None);
            };
            let r64 = f64(x, y);
            let r32 = f32(x as u32, y as u32);
            if r64 != r32 {
                return Ok(None);
            }
            if let Some(v) = decidable(phase_lt_mono(fm.m)?, r64) {
                return Ok(Some(v));
            }
            Ok(Some(fm.mk_lit(Lit::Bool(r64))?))
        }
        F::BinaryUSize(f64, f32) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_usize_lit(fm.m, &a)? else {
                return Ok(None);
            };
            let Some(y) = get_usize_lit(fm.m, &b)? else {
                return Ok(None);
            };
            let r64 = f64(x, y);
            let r32 = f32(x as u32, y as u32);
            // v4.36 compares the 64-bit result truncated; earlier versions the 32-bit one widened.
            let agree = if slean_version::LEAN_MINOR >= 36 {
                r64 as u32 == r32
            } else {
                r32 as u64 == r64
            };
            if !agree {
                return Ok(None);
            }
            Ok(Some(mk_usize_lit(r64)))
        }
        F::UnaryUSize(f64, f32) => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(x) = get_usize_lit(fm.m, &a)? else {
                return Ok(None);
            };
            let r64 = f64(x);
            if r64 as u32 != f32(x as u32) {
                return Ok(None);
            }
            Ok(Some(mk_usize_lit(r64)))
        }
        F::UnaryToUSize(ty, f64, f32) => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, *ty, &a)? else {
                return Ok(None);
            };
            let r64 = f64(&x);
            if r64 as u32 != f32(&x) {
                return Ok(None);
            }
            Ok(Some(mk_usize_lit(r64)))
        }
        F::UnaryOfUSize(f64, f32) => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(x) = get_usize_lit(fm.m, &a)? else {
                return Ok(None);
            };
            let r64 = f64(x);
            if r64 != f32(x as u32) {
                return Ok(None);
            }
            Ok(Some(fm.mk_lit(r64)?))
        }
        F::LeftNeutralUSize(n64, n32) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_usize_lit(fm.m, &a)? else {
                return Ok(None);
            };
            if !(x == *n64 && x as u32 == *n32) {
                return Ok(None);
            }
            Ok(Some(LetValue::fvar(b, LArray::new())))
        }
        F::RightNeutralUSize(n64, n32) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(y) = get_usize_lit(fm.m, &b)? else {
                return Ok(None);
            };
            if !(y == *n64 && y as u32 == *n32) {
                return Ok(None);
            }
            Ok(Some(LetValue::fvar(a, LArray::new())))
        }
        F::LeftAnnihilatorUSize(a64, a32, z64) => {
            let [first, _] = args else { return Ok(None) };
            let Some(a) = fvar_arg(first) else {
                return Ok(None);
            };
            let Some(x) = get_usize_lit(fm.m, &a)? else {
                return Ok(None);
            };
            if !(x == *a64 && x as u32 == *a32) {
                return Ok(None);
            }
            Ok(Some(mk_usize_lit(*z64)))
        }
        F::RightAnnihilatorUSize(a64, a32, z64) => {
            let [_, second] = args else { return Ok(None) };
            let Some(b) = fvar_arg(second) else {
                return Ok(None);
            };
            let Some(y) = get_usize_lit(fm.m, &b)? else {
                return Ok(None);
            };
            if !(y == *a64 && y as u32 == *a32) {
                return Ok(None);
            }
            Ok(Some(mk_usize_lit(*z64)))
        }
        F::LeftNeutral(ty, n) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, *ty, &a)? else {
                return Ok(None);
            };
            if x != *n {
                return Ok(None);
            }
            Ok(Some(LetValue::fvar(b, LArray::new())))
        }
        F::RightNeutral(ty, n) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(y) = get_lit(fm.m, *ty, &b)? else {
                return Ok(None);
            };
            if y != *n {
                return Ok(None);
            }
            Ok(Some(LetValue::fvar(a, LArray::new())))
        }
        F::LeftAnnihilator(ty, ann, zero) => {
            let [first, _] = args else { return Ok(None) };
            let Some(a) = fvar_arg(first) else {
                return Ok(None);
            };
            let Some(x) = get_lit(fm.m, *ty, &a)? else {
                return Ok(None);
            };
            if x != *ann {
                return Ok(None);
            }
            Ok(Some(fm.mk_lit(zero.clone())?))
        }
        F::RightAnnihilator(ty, ann, zero) => {
            let [_, second] = args else { return Ok(None) };
            let Some(b) = fvar_arg(second) else {
                return Ok(None);
            };
            let Some(y) = get_lit(fm.m, *ty, &b)? else {
                return Ok(None);
            };
            if y != *ann {
                return Ok(None);
            }
            Ok(Some(fm.mk_lit(zero.clone())?))
        }
        F::SameArg(zero) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            if a != b {
                return Ok(None);
            }
            Ok(Some(fm.mk_lit(zero.clone())?))
        }
        F::SameArgUSize(z64) => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            if a != b {
                return Ok(None);
            }
            Ok(Some(mk_usize_lit(*z64)))
        }
        F::Idempotent => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            if a != b {
                return Ok(None);
            }
            Ok(Some(LetValue::fvar(a, LArray::new())))
        }
        F::Shift(shift, ty, kind) => {
            let shift_name = name(shift);
            if crate::compiler::lcnf::phase_ext::get_decl_q(fm.m, shift_name.clone())?
                .get()
                .is_none()
            {
                return Ok(None);
            }
            let [x, y] = args else { return Ok(None) };
            let (other, lit_arg) = match kind {
                ShiftKind::Div | ShiftKind::MulRhs => (x.clone(), y),
                ShiftKind::MulLhs => (y.clone(), x),
            };
            let Some(f) = fvar_arg(lit_arg) else {
                return Ok(None);
            };
            let Some(v) = get_lit(fm.m, *ty, &f)? else {
                return Ok(None);
            };
            let exponent = ty_log2(&v);
            if ty_pow2(&exponent) != v {
                return Ok(None);
            }
            let shift_lit = fm.mk_aux_lit(exponent)?;
            Ok(Some(LetValue::r#const(
                shift_name,
                lean_types::List::nil(),
                LArray::from_vec(vec![other, Arg::fvar(shift_lit)]),
            )))
        }
        F::DivShiftUSize | F::MulRhsShiftUSize | F::MulLhsShiftUSize => {
            let shift = if matches!(f, F::DivShiftUSize) {
                "shiftRight"
            } else {
                "shiftLeft"
            };
            let shift_name = name(&["USize", shift]);
            if crate::compiler::lcnf::phase_ext::get_decl_q(fm.m, shift_name.clone())?
                .get()
                .is_none()
            {
                return Ok(None);
            }
            let [x, y] = args else { return Ok(None) };
            let (other, lit_arg) = if matches!(f, F::MulLhsShiftUSize) {
                (y.clone(), x)
            } else {
                (x.clone(), y)
            };
            let Some(fv) = fvar_arg(lit_arg) else {
                return Ok(None);
            };
            let Some(v) = get_usize_lit(fm.m, &fv)? else {
                return Ok(None);
            };
            let Some(exponent) = usize_pow2_exponent(v) else {
                return Ok(None);
            };
            let shift_lit = fm.mk_aux_let_decl(mk_usize_lit(exponent))?;
            Ok(Some(LetValue::r#const(
                shift_name,
                lean_types::List::nil(),
                LArray::from_vec(vec![other, Arg::fvar(shift_lit)]),
            )))
        }
        F::First(fs) => {
            let backup = fm.aux.len();
            for g in fs {
                if let Some(r) = run(fm, g, args)? {
                    return Ok(Some(r));
                }
                fm.aux.truncate(backup);
            }
            Ok(None)
        }
        F::NatPow => {
            let Some((a, b)) = args2(args) else {
                return Ok(None);
            };
            let Some(x) = get_nat_lit(fm.m, &a)? else {
                return Ok(None);
            };
            let Some(y) = get_nat_lit(fm.m, &b)? else {
                return Ok(None);
            };
            // `natPowThreshold := 256`.
            if y < Nat::small(256) {
                Ok(Some(LetValue::lit(LitValue::nat(nat_pow(&x, &y)))))
            } else {
                Ok(None)
            }
        }
        F::OfNat(mk) => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(v) = get_nat_lit(fm.m, &a)? else {
                return Ok(None);
            };
            Ok(Some(LetValue::lit(mk(&v))))
        }
        F::OfNatLT(mk) => {
            let [first, _] = args else { return Ok(None) };
            let Some(a) = fvar_arg(first) else {
                return Ok(None);
            };
            let Some(v) = get_nat_lit(fm.m, &a)? else {
                return Ok(None);
            };
            Ok(Some(LetValue::lit(mk(&v))))
        }
        F::CharOfNat => {
            if phase_lt_mono(fm.m)? {
                return Ok(None);
            }
            run(fm, &F::OfNat(|v| LitValue::uint32(char_of_nat(v))), args)
        }
        F::ToNat => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(v) = find_let_value(fm.m, &a)? else {
                return Ok(None);
            };
            let LetValueView::Lit { value } = v.view() else {
                return Ok(None);
            };
            Ok(match value.view() {
                LitValueView::Uint8 { val } => {
                    Some(LetValue::lit(LitValue::nat(Nat::from_u64(val as u64))))
                }
                LitValueView::Uint16 { val } => {
                    Some(LetValue::lit(LitValue::nat(Nat::from_u64(val as u64))))
                }
                LitValueView::Uint32 { val } => {
                    Some(LetValue::lit(LitValue::nat(Nat::from_u64(val as u64))))
                }
                LitValueView::Uint64 { val } => {
                    Some(LetValue::lit(LitValue::nat(Nat::from_u64(val))))
                }
                LitValueView::Usize { val } => {
                    if (val as u32) as u64 == val {
                        Some(LetValue::lit(LitValue::nat(Nat::from_u64(val))))
                    } else {
                        None
                    }
                }
                _ => None,
            })
        }
        F::GetObjTagNat => {
            use lean_types::lean::declaration::{
                ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
            };
            let [_, second] = args else { return Ok(None) };
            let Some(f) = fvar_arg(second) else {
                return Ok(None);
            };
            let Some(v) = find_let_value(fm.m, &f)? else {
                return Ok(None);
            };
            let LetValueView::Const { decl_name, .. } = v.view() else {
                return Ok(None);
            };
            let env = crate::core::rt::core_m::CoreOps::env(fm.m.inner());
            let found = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
            let Some(ConstantInfoView::CtorInfo { val: ctor_val }) = found.get().map(|c| c.view())
            else {
                return Ok(None);
            };
            let found_ind = crate::env::environment::find_q(env, ctor_val.induct().clone(), false);
            let Some(ConstantInfoView::InductInfo { val: ind_val }) =
                found_ind.get().map(|c| c.view())
            else {
                return Ok(None);
            };
            let num_ctors = ind_val.ctors().iter().count();
            if num_ctors == 1
                || crate::compiler::lcnf::util::is_runtime_builtin_type(
                    ind_val.to_constant_val().name(),
                )
            {
                return Ok(None);
            }
            Ok(Some(LetValue::lit(LitValue::nat(ctor_val.cidx().clone()))))
        }
        F::NatCtorIdx => {
            let Some(a) = args1(args) else {
                return Ok(None);
            };
            let Some(v) = get_nat_lit(fm.m, &a)? else {
                return Ok(None);
            };
            Ok(Some(LetValue::lit(LitValue::nat(Nat::small(
                if v == Nat::small(0) { 0 } else { 1 },
            )))))
        }
        F::ArrayLiteral => {
            let [_, second] = args else { return Ok(None) };
            let Some(f) = fvar_arg(second) else {
                return Ok(None);
            };
            let Some((list, typ, level)) = get_pseudo_list_literal(fm.m, f)? else {
                return Ok(None);
            };
            Ok(Some(mk_pseudo_array_literal(fm, &list, typ, level)?))
        }
        F::TaskGet => {
            let [_, second] = args else { return Ok(None) };
            let Some(f) = fvar_arg(second) else {
                return Ok(None);
            };
            let Some(v) = find_let_value(fm.m, &f)? else {
                return Ok(None);
            };
            let LetValueView::Const {
                decl_name,
                args: targs,
                ..
            } = v.view()
            else {
                return Ok(None);
            };
            if *decl_name != name(&["Task", "pure"]) || targs.len() != 2 {
                return Ok(None);
            }
            Ok(match targs.iter().nth(1).unwrap().view() {
                ArgView::Erased => Some(LetValue::erased()),
                ArgView::Fvar { fvar_id } => Some(LetValue::fvar(fvar_id.clone(), LArray::new())),
                _ => None,
            })
        }
    }
}

/// `getPseudoListLiteral fvarId`: the elements, element type and level of a `List.cons` chain
/// ending in `List.nil`.
fn get_pseudo_list_literal(
    m: &mut CompilerM<'_>,
    f: FVarId,
) -> Res<Option<(Vec<FVarId>, Expr, Level)>> {
    let mut f = f;
    let mut ids: Vec<FVarId> = Vec::new();
    loop {
        let Some(e) = find_let_value(m, &f)? else {
            return Ok(None);
        };
        let LetValueView::Const {
            decl_name,
            us,
            args,
        } = e.view()
        else {
            return Ok(None);
        };
        if *decl_name == name(&["List", "nil"]) {
            let us: Vec<Level> = us.iter().cloned().collect();
            let args: Vec<Arg> = args.iter().cloned().collect();
            if let ([u], [a]) = (us.as_slice(), args.as_slice()) {
                if let ArgView::Type { expr } = a.view() {
                    return Ok(Some((ids, expr.clone(), u.clone())));
                }
            }
            return Ok(None);
        }
        if *decl_name == name(&["List", "cons"]) {
            let args: Vec<Arg> = args.iter().cloned().collect();
            if let [_, h, t] = args.as_slice() {
                if let (Some(h), Some(t)) = (fvar_arg(h), fvar_arg(t)) {
                    // `go t (h :: fvarIds)`, reversed at the end: the elements in order.
                    ids.push(h);
                    f = t;
                    continue;
                }
            }
        }
        return Ok(None);
    }
}

/// `mkPseudoArrayLiteral elements typ typLevel`.
fn mk_pseudo_array_literal(
    fm: &mut FolderM<'_, '_>,
    elements: &[FVarId],
    typ: Expr,
    level: Level,
) -> Res<LetValue> {
    let size_lit = fm.mk_aux_lit(Lit::Nat(Nat::from_u64(elements.len() as u64)))?;
    let lvls = || lean_types::List::from_vec(vec![level.clone()]);
    let mut literal = fm.mk_aux_let_decl(LetValue::r#const(
        name(&["Array", "mkEmpty"]),
        lvls(),
        LArray::from_vec(vec![Arg::r#type(typ.clone()), Arg::fvar(size_lit)]),
    ))?;
    for el in elements {
        literal = fm.mk_aux_let_decl(LetValue::r#const(
            name(&["Array", "push"]),
            lvls(),
            LArray::from_vec(vec![
                Arg::r#type(typ.clone()),
                Arg::fvar(literal),
                Arg::fvar(el.clone()),
            ]),
        ))?;
    }
    Ok(LetValue::fvar(literal, LArray::new()))
}

// ---------------------------------------------------------------------------------------------
// The builtin folder table (`arithmeticFolders ++ relationFolders ++ conversionFolders ++
// higherOrderLiteralFolders ++ stringFolders ++ hashFolders ++ charFolders ++ taskFolders`)

fn nat(l: Lit) -> Nat {
    match l {
        Lit::Nat(n) => n,
        _ => unreachable!(),
    }
}

fn s(l: Lit) -> String {
    match l {
        Lit::Str(s) => s,
        _ => unreachable!(),
    }
}

macro_rules! uint_ops {
    ($m:ident, $t:ty, $ctor:ident, $bits:expr) => {
        mod $m {
            use super::Lit;
            pub const MAX: $t = <$t>::MAX;
            pub fn g(l: Lit) -> $t {
                match l {
                    Lit::$ctor(v) => v,
                    _ => unreachable!(),
                }
            }
            pub fn add(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a).wrapping_add(g(b)))
            }
            pub fn sub(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a).wrapping_sub(g(b)))
            }
            pub fn mul(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a).wrapping_mul(g(b)))
            }
            pub fn div(a: Lit, b: Lit) -> Lit {
                let y = g(b);
                Lit::$ctor(if y == 0 { 0 } else { g(a) / y })
            }
            pub fn rem(a: Lit, b: Lit) -> Lit {
                let (x, y) = (g(a), g(b));
                Lit::$ctor(if y == 0 { x } else { x % y })
            }
            pub fn shl(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a).wrapping_shl((g(b) % $bits) as u32))
            }
            pub fn shr(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a).wrapping_shr((g(b) % $bits) as u32))
            }
            pub fn land(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a) & g(b))
            }
            pub fn lor(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a) | g(b))
            }
            pub fn xor(a: Lit, b: Lit) -> Lit {
                Lit::$ctor(g(a) ^ g(b))
            }
            pub fn complement(a: Lit) -> Lit {
                Lit::$ctor(!g(a))
            }
            pub fn neg(a: Lit) -> Lit {
                Lit::$ctor(g(a).wrapping_neg())
            }
            pub fn eq(a: &Lit, b: &Lit) -> bool {
                g(a.clone()) == g(b.clone())
            }
            pub fn lt(a: &Lit, b: &Lit) -> bool {
                g(a.clone()) < g(b.clone())
            }
            pub fn le(a: &Lit, b: &Lit) -> bool {
                g(a.clone()) <= g(b.clone())
            }
            /// `UIntN.ofNat n` (modulo `2^N`).
            pub fn of_nat(n: &lean_obj::Nat) -> $t {
                match n.to_u64() {
                    Some(v) => v as $t,
                    None => {
                        let m = super::nat_mod(
                            n,
                            &super::nat_pow(&lean_obj::Nat::small(2), &lean_obj::Nat::small($bits)),
                        );
                        m.to_u64().unwrap() as $t
                    }
                }
            }
            /// `UIntN.ofNatClamp n`.
            pub fn of_nat_clamp(l: Lit) -> Lit {
                let n = super::nat(l);
                Lit::$ctor(match n.to_u64() {
                    Some(v) if v <= <$t>::MAX as u64 => v as $t,
                    _ => <$t>::MAX,
                })
            }
        }
    };
}

uint_ops!(u8ops, u8, U8, 8);
uint_ops!(u16ops, u16, U16, 16);
uint_ops!(u32ops, u32, U32, 32);
uint_ops!(u64ops, u64, U64, 64);

/// `Nat.toUInt64 n` (`n` modulo `2^64`); the narrower `Nat.toUIntN` are its truncations.
pub(crate) fn nat_to_u64_wrapping(n: &lean_obj::Nat) -> u64 {
    u64ops::of_nat(n)
}

fn nat_add(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat(a).add(&nat(b)))
}
fn nat_sub(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat(a).sub(&nat(b)))
}
fn nat_mul(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat(a).mul(&nat(b)))
}
fn nat_div_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_div(&nat(a), &nat(b)))
}
fn nat_mod_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_mod(&nat(a), &nat(b)))
}
fn nat_shl_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_shiftl(&nat(a), &nat(b)))
}
fn nat_shr_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_shiftr(&nat(a), &nat(b)))
}
fn nat_land_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_land(&nat(a), &nat(b)))
}
fn nat_lor_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_lor(&nat(a), &nat(b)))
}
fn nat_xor_l(a: Lit, b: Lit) -> Lit {
    Lit::Nat(nat_xor(&nat(a), &nat(b)))
}
fn nat_beq(a: Lit, b: Lit) -> Lit {
    Lit::Bool(nat(a) == nat(b))
}
fn nat_ble(a: Lit, b: Lit) -> Lit {
    Lit::Bool(nat(a) <= nat(b))
}
fn nat_blt(a: Lit, b: Lit) -> Lit {
    Lit::Bool(nat(a) < nat(b))
}
fn nat_test_bit(a: Lit, b: Lit) -> Lit {
    Lit::Bool(slean_init::arith::init::data::nat::bitwise::basic::test_bit(&nat(a), &nat(b)))
}
fn nat_dec_eq(a: &Lit, b: &Lit) -> bool {
    a == b
}
fn nat_dec_lt(a: &Lit, b: &Lit) -> bool {
    nat(a.clone()) < nat(b.clone())
}
fn nat_dec_le(a: &Lit, b: &Lit) -> bool {
    nat(a.clone()) <= nat(b.clone())
}
fn lit_eq(a: &Lit, b: &Lit) -> bool {
    a == b
}

fn n(v: usize) -> Lit {
    Lit::Nat(Nat::small(v))
}

fn bool_to_u64(l: &Lit) -> u64 {
    matches!(l, Lit::Bool(true)) as u64
}

/// The builtin folder for `n`, if `builtinFolders` has one.
fn builtin_folder(name_str: &str) -> Option<F> {
    if slean_version::LEAN_MINOR < 36 {
        return builtin_folder_le_4_35(name_str);
    }
    use F::*;
    use Ty::{Bool as B, Nat as N, Str as S, U8, U16, U32, U64};
    macro_rules! uint_arith {
        ($ops:ident, $ty:expr, $ctor:ident, $shl:expr, $shr:expr) => {
            match name_str.rsplit('.').next().unwrap() {
                "add" => First(vec![
                    Binary($ty, $ty, $ops::add),
                    left_right_neutral($ty, Lit::$ctor(0)),
                ]),
                "sub" => First(vec![
                    Binary($ty, $ty, $ops::sub),
                    RightNeutral($ty, Lit::$ctor(0)),
                    SameArg(Lit::$ctor(0)),
                ]),
                "mul" => First(vec![
                    Binary($ty, $ty, $ops::mul),
                    left_right_neutral($ty, Lit::$ctor(1)),
                    left_right_annihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                    mul_shift($shl, $ty),
                ]),
                "div" => First(vec![
                    Binary($ty, $ty, $ops::div),
                    RightNeutral($ty, Lit::$ctor(1)),
                    LeftAnnihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                    Shift($shr, $ty, ShiftKind::Div),
                ]),
                "mod" => First(vec![
                    Binary($ty, $ty, $ops::rem),
                    RightNeutral($ty, Lit::$ctor(0)),
                    LeftAnnihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                    RightAnnihilator($ty, Lit::$ctor(1), Lit::$ctor(0)),
                    SameArg(Lit::$ctor(0)),
                ]),
                "shiftLeft" => First(vec![
                    Binary($ty, $ty, $ops::shl),
                    RightNeutral($ty, Lit::$ctor(0)),
                    LeftAnnihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                ]),
                "shiftRight" => First(vec![
                    Binary($ty, $ty, $ops::shr),
                    RightNeutral($ty, Lit::$ctor(0)),
                    LeftAnnihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                ]),
                "land" => First(vec![
                    Binary($ty, $ty, $ops::land),
                    left_right_annihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                    left_right_neutral($ty, Lit::$ctor($ops::MAX)),
                    Idempotent,
                ]),
                "lor" => First(vec![
                    Binary($ty, $ty, $ops::lor),
                    left_right_neutral($ty, Lit::$ctor(0)),
                    left_right_annihilator($ty, Lit::$ctor($ops::MAX), Lit::$ctor($ops::MAX)),
                    Idempotent,
                ]),
                "xor" => First(vec![
                    Binary($ty, $ty, $ops::xor),
                    left_right_neutral($ty, Lit::$ctor(0)),
                    SameArg(Lit::$ctor(0)),
                ]),
                "complement" => Unary($ty, $ops::complement),
                "neg" => Unary($ty, $ops::neg),
                "decEq" => BinaryDecision($ty, $ty, $ops::eq),
                "decLt" => BinaryDecision($ty, $ty, $ops::lt),
                "decLe" => BinaryDecision($ty, $ty, $ops::le),
                "ofNat" => OfNat(|v| LitValue::from_lit($ty, v)),
                // v4.34 on (`conversionFolders`' `UIntN.ofNatLT` entries).
                "ofNatLT" if slean_version::LEAN_MINOR != 33 => {
                    OfNatLT(|v| LitValue::from_lit($ty, v))
                }
                "toNat" => ToNat,
                "ofNatClamp" => Unary(N, $ops::of_nat_clamp),
                _ => return None,
            }
        };
    }
    let f = match name_str {
        "Nat.succ" => Unary(N, |a| Lit::Nat(nat(a).add(&Nat::small(1)))),
        "Nat.reprFast" => Unary(N, |a| {
            Lit::Str(
                slean_init::core_data::init::data::repr::nat_repr_fast(nat(a))
                    .as_str()
                    .to_string(),
            )
        }),
        "Nat.add" => First(vec![Binary(N, N, nat_add), left_right_neutral(N, n(0))]),
        "Nat.sub" => First(vec![
            Binary(N, N, nat_sub),
            LeftAnnihilator(N, n(0), n(0)),
            RightNeutral(N, n(0)),
            SameArg(n(0)),
        ]),
        "Nat.mul" => First(vec![
            Binary(N, N, nat_mul),
            left_right_neutral(N, n(1)),
            left_right_annihilator(N, n(0), n(0)),
        ]),
        "Nat.div" => First(vec![
            Binary(N, N, nat_div_l),
            RightNeutral(N, n(1)),
            LeftAnnihilator(N, n(0), n(0)),
            Shift(&["Nat", "shiftRight"], N, ShiftKind::Div),
        ]),
        "Nat.mod" => First(vec![
            Binary(N, N, nat_mod_l),
            RightNeutral(N, n(0)),
            LeftAnnihilator(N, n(0), n(0)),
            RightAnnihilator(N, n(1), n(0)),
            SameArg(n(0)),
        ]),
        "Nat.shiftLeft" => First(vec![
            if slean_version::TARGET.minor() >= 37 {
                NatShiftLeft
            } else {
                Binary(N, N, nat_shl_l)
            },
            RightNeutral(N, n(0)),
            LeftAnnihilator(N, n(0), n(0)),
        ]),
        "Nat.shiftRight" => First(vec![
            Binary(N, N, nat_shr_l),
            RightNeutral(N, n(0)),
            LeftAnnihilator(N, n(0), n(0)),
        ]),
        "Nat.land" => First(vec![
            Binary(N, N, nat_land_l),
            left_right_annihilator(N, n(0), n(0)),
            Idempotent,
        ]),
        "Nat.lor" => First(vec![
            Binary(N, N, nat_lor_l),
            left_right_neutral(N, n(0)),
            Idempotent,
        ]),
        "Nat.xor" => First(vec![
            Binary(N, N, nat_xor_l),
            left_right_neutral(N, n(0)),
            SameArg(n(0)),
        ]),
        "Nat.pow" => First(vec![
            NatPow,
            RightNeutral(N, n(1)),
            RightAnnihilator(N, n(0), n(1)),
            LeftAnnihilator(N, n(1), n(1)),
        ]),
        "Nat.nextPowerOfTwo" => Unary(N, |a| Lit::Nat(nat_next_power_of_two(&nat(a)))),
        "Nat.decEq" => BinaryDecision(N, N, nat_dec_eq),
        "Nat.decLt" => BinaryDecision(N, N, nat_dec_lt),
        "Nat.decLe" => BinaryDecision(N, N, nat_dec_le),
        "Nat.beq" => Binary(N, N, nat_beq),
        "Nat.ble" => First(vec![
            Binary(N, N, nat_ble),
            LeftAnnihilator(N, n(0), Lit::Bool(true)),
        ]),
        "Nat.blt" => First(vec![
            Binary(N, N, nat_blt),
            RightAnnihilator(N, n(0), Lit::Bool(false)),
        ]),
        "Nat.testBit" => First(vec![
            Binary(N, N, nat_test_bit),
            LeftAnnihilator(N, n(0), Lit::Bool(false)),
        ]),
        "Nat.ctorIdx" => NatCtorIdx,
        "Bool.decEq" => BinaryDecision(B, B, lit_eq),
        "String.decEq" => BinaryDecision(S, S, lit_eq),
        "USize.add" => First(vec![
            BinaryUSize(u64::wrapping_add, u32::wrapping_add),
            left_right_neutral_usize(0, 0),
        ]),
        "USize.sub" => First(vec![
            BinaryUSize(u64::wrapping_sub, u32::wrapping_sub),
            RightNeutralUSize(0, 0),
            SameArgUSize(0),
        ]),
        "USize.mul" => First(vec![
            BinaryUSize(u64::wrapping_mul, u32::wrapping_mul),
            left_right_neutral_usize(1, 1),
            left_right_annihilator_usize(0, 0, 0),
            mul_shift_usize(),
        ]),
        "USize.div" => First(vec![
            BinaryUSize(
                |x, y| if y == 0 { 0 } else { x / y },
                |x, y| if y == 0 { 0 } else { x / y },
            ),
            RightNeutralUSize(1, 1),
            LeftAnnihilatorUSize(0, 0, 0),
            DivShiftUSize,
        ]),
        "USize.mod" => First(vec![
            BinaryUSize(
                |x, y| if y == 0 { x } else { x % y },
                |x, y| if y == 0 { x } else { x % y },
            ),
            RightNeutralUSize(0, 0),
            LeftAnnihilatorUSize(0, 0, 0),
            RightAnnihilatorUSize(1, 1, 0),
            SameArgUSize(0),
        ]),
        "USize.shiftLeft" => First(vec![
            BinaryUSize(
                |x, y| x.wrapping_shl((y % 64) as u32),
                |x, y| x.wrapping_shl(y % 32),
            ),
            RightNeutralUSize(0, 0),
            LeftAnnihilatorUSize(0, 0, 0),
        ]),
        "USize.shiftRight" => First(vec![
            BinaryUSize(
                |x, y| x.wrapping_shr((y % 64) as u32),
                |x, y| x.wrapping_shr(y % 32),
            ),
            RightNeutralUSize(0, 0),
            LeftAnnihilatorUSize(0, 0, 0),
        ]),
        "USize.land" => First(vec![
            BinaryUSize(|x, y| x & y, |x, y| x & y),
            left_right_annihilator_usize(0, 0, 0),
            left_right_neutral_usize(u64::MAX, u32::MAX),
            Idempotent,
        ]),
        "USize.lor" => First(vec![
            BinaryUSize(|x, y| x | y, |x, y| x | y),
            left_right_neutral_usize(0, 0),
            left_right_annihilator_usize(u64::MAX, u32::MAX, u64::MAX),
            Idempotent,
        ]),
        "USize.xor" => First(vec![
            BinaryUSize(|x, y| x ^ y, |x, y| x ^ y),
            left_right_neutral_usize(0, 0),
            SameArgUSize(0),
        ]),
        "USize.neg" => UnaryUSize(u64::wrapping_neg, u32::wrapping_neg),
        "USize.decEq" => BinaryUSizeDecision(|x, y| x == y, |x, y| x == y),
        "USize.decLt" => BinaryUSizeDecision(|x, y| x < y, |x, y| x < y),
        "USize.decLe" => BinaryUSizeDecision(|x, y| x <= y, |x, y| x <= y),
        "USize.ofNat" => OfNat(|v| LitValue::usize(u64ops::of_nat(v))),
        "USize.toNat" => ToNat,
        "USize.ofNatClamp" => UnaryToUSize(
            N,
            |l| match nat(l.clone()).to_u64() {
                Some(v) => v,
                None => u64::MAX,
            },
            |l| match nat(l.clone()).to_u64() {
                Some(v) if v <= u32::MAX as u64 => v as u32,
                _ => u32::MAX,
            },
        ),
        "Char.ofNat" => CharOfNat,
        "Char.utf8Size" => Unary(Ty::Char, |c| match c {
            Lit::Char(c) => Lit::Nat(slean_init::core_data::init::prelude::char_utf8_size(
                // A Lean `Char` is a Unicode scalar value; U+FFFD has the surrogates' 3 bytes.
                char::from_u32(c).unwrap_or(char::REPLACEMENT_CHARACTER),
            )),
            _ => unreachable!(),
        }),
        "UInt8.toUInt16" => Unary(U8, |a| Lit::U16(u8ops::g(a) as u16)),
        "UInt8.toUInt32" => Unary(U8, |a| Lit::U32(u8ops::g(a) as u32)),
        "UInt8.toUInt64" => Unary(U8, |a| Lit::U64(u8ops::g(a) as u64)),
        "UInt8.toUSize" => UnaryToUSize(
            U8,
            |a| u8ops::g(a.clone()) as u64,
            |a| u8ops::g(a.clone()) as u32,
        ),
        "UInt16.toUInt8" => Unary(U16, |a| Lit::U8(u16ops::g(a) as u8)),
        "UInt16.toUInt32" => Unary(U16, |a| Lit::U32(u16ops::g(a) as u32)),
        "UInt16.toUInt64" => Unary(U16, |a| Lit::U64(u16ops::g(a) as u64)),
        "UInt16.toUSize" => UnaryToUSize(
            U16,
            |a| u16ops::g(a.clone()) as u64,
            |a| u16ops::g(a.clone()) as u32,
        ),
        "UInt32.toUInt8" => Unary(U32, |a| Lit::U8(u32ops::g(a) as u8)),
        "UInt32.toUInt16" => Unary(U32, |a| Lit::U16(u32ops::g(a) as u16)),
        "UInt32.toUInt64" => Unary(U32, |a| Lit::U64(u32ops::g(a) as u64)),
        "UInt32.toUSize" => UnaryToUSize(
            U32,
            |a| u32ops::g(a.clone()) as u64,
            |a| u32ops::g(a.clone()),
        ),
        "UInt64.toUInt8" => Unary(U64, |a| Lit::U8(u64ops::g(a) as u8)),
        "UInt64.toUInt16" => Unary(U64, |a| Lit::U16(u64ops::g(a) as u16)),
        "UInt64.toUInt32" => Unary(U64, |a| Lit::U32(u64ops::g(a) as u32)),
        "UInt64.toUSize" => UnaryToUSize(
            U64,
            |a| u64ops::g(a.clone()),
            |a| u64ops::g(a.clone()) as u32,
        ),
        "USize.toUInt8" => UnaryOfUSize(|x| Lit::U8(x as u8), |x| Lit::U8(x as u8)),
        "USize.toUInt16" => UnaryOfUSize(|x| Lit::U16(x as u16), |x| Lit::U16(x as u16)),
        "USize.toUInt32" => UnaryOfUSize(|x| Lit::U32(x as u32), Lit::U32),
        "USize.toUInt64" => UnaryOfUSize(Lit::U64, |x| Lit::U64(x as u64)),
        "Bool.toNat" => Unary(B, |a| Lit::Nat(Nat::small(bool_to_u64(&a) as usize))),
        "Bool.toUInt8" => Unary(B, |a| Lit::U8(bool_to_u64(&a) as u8)),
        "Bool.toUInt16" => Unary(B, |a| Lit::U16(bool_to_u64(&a) as u16)),
        "Bool.toUInt32" => Unary(B, |a| Lit::U32(bool_to_u64(&a) as u32)),
        "Bool.toUInt64" => Unary(B, |a| Lit::U64(bool_to_u64(&a))),
        "Bool.toUSize" => UnaryToUSize(B, bool_to_u64, |a| bool_to_u64(a) as u32),
        "Lean.Compiler.LCNF.getObjTagNat" | "getObjTagNat" => GetObjTagNat,
        "List.toArray" => ArrayLiteral,
        "String.append" => First(vec![
            Binary(S, S, |a, b| Lit::Str(s(a) + &s(b))),
            left_right_neutral(S, Lit::Str(String::new())),
        ]),
        "String.length" => Unary(S, |a| Lit::Nat(Nat::from_u64(s(a).chars().count() as u64))),
        "String.push" => Binary(S, Ty::Char, |a, c| {
            let mut st = s(a);
            if let Lit::Char(c) = c {
                st.push(char::from_u32(c).unwrap_or('\0'));
            }
            Lit::Str(st)
        }),
        "String.hash" => Unary(S, |a| {
            Lit::U64(slean_rt_std::string::hash(&LString::new(&s(a))))
        }),
        "String.utf8ByteSize" => Unary(S, |a| Lit::Nat(Nat::from_u64(s(a).len() as u64))),
        "mixHash" => Binary(U64, U64, |a, b| {
            Lit::U64(uint64_mix_hash(u64ops::g(a), u64ops::g(b)))
        }),
        "Task.get" => TaskGet,
        _ => {
            let (ty_name, _) = name_str.split_once('.')?;
            return Some(match ty_name {
                "UInt8" => uint_arith!(
                    u8ops,
                    U8,
                    U8,
                    &["UInt8", "shiftLeft"],
                    &["UInt8", "shiftRight"]
                ),
                "UInt16" => uint_arith!(
                    u16ops,
                    U16,
                    U16,
                    &["UInt16", "shiftLeft"],
                    &["UInt16", "shiftRight"]
                ),
                "UInt32" => uint_arith!(
                    u32ops,
                    U32,
                    U32,
                    &["UInt32", "shiftLeft"],
                    &["UInt32", "shiftRight"]
                ),
                "UInt64" => uint_arith!(
                    u64ops,
                    U64,
                    U64,
                    &["UInt64", "shiftLeft"],
                    &["UInt64", "shiftRight"]
                ),
                _ => return None,
            });
        }
    };
    Some(f)
}

/// The builtin folder for `n` on v4.33 to v4.35 (spec 036 FR4): those versions' `builtinFolders`
/// (`arithmeticFolders ++ relationFolders ++ conversionFolders ++ higherOrderLiteralFolders ++
/// stringFolders ++ taskFolders` of their `Lean/Compiler/LCNF/Simp/ConstantFold.lean`), which v4.36
/// extended (`mod`, `neg`, `complement`, `sameArg`, `idempotent`, annihilators of shifts and
/// divisions, `Nat.beq`/`ble`/`blt`/`testBit`, more conversions, `hashFolders`, `charFolders`).
fn builtin_folder_le_4_35(name_str: &str) -> Option<F> {
    use F::*;
    use Ty::{Bool as B, Nat as N, Str as S, U8, U16, U32, U64};
    macro_rules! uint_arith {
        ($ops:ident, $ty:expr, $ctor:ident, $shl:expr, $shr:expr) => {
            match name_str.rsplit('.').next().unwrap() {
                "add" => First(vec![
                    Binary($ty, $ty, $ops::add),
                    left_right_neutral($ty, Lit::$ctor(0)),
                ]),
                "sub" => First(vec![
                    Binary($ty, $ty, $ops::sub),
                    RightNeutral($ty, Lit::$ctor(0)),
                ]),
                "mul" => First(vec![
                    Binary($ty, $ty, $ops::mul),
                    left_right_neutral($ty, Lit::$ctor(1)),
                    left_right_annihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                    mul_shift($shl, $ty),
                ]),
                "div" => First(vec![
                    Binary($ty, $ty, $ops::div),
                    RightNeutral($ty, Lit::$ctor(1)),
                    Shift($shr, $ty, ShiftKind::Div),
                ]),
                "shiftLeft" => First(vec![
                    Binary($ty, $ty, $ops::shl),
                    RightNeutral($ty, Lit::$ctor(0)),
                ]),
                "shiftRight" => First(vec![
                    Binary($ty, $ty, $ops::shr),
                    RightNeutral($ty, Lit::$ctor(0)),
                ]),
                "land" => First(vec![
                    Binary($ty, $ty, $ops::land),
                    left_right_annihilator($ty, Lit::$ctor(0), Lit::$ctor(0)),
                ]),
                "lor" => First(vec![
                    Binary($ty, $ty, $ops::lor),
                    left_right_neutral($ty, Lit::$ctor(0)),
                ]),
                "xor" => First(vec![
                    Binary($ty, $ty, $ops::xor),
                    left_right_neutral($ty, Lit::$ctor(0)),
                ]),
                "decEq" => BinaryDecision($ty, $ty, $ops::eq),
                "decLt" => BinaryDecision($ty, $ty, $ops::lt),
                "decLe" => BinaryDecision($ty, $ty, $ops::le),
                "ofNat" => OfNat(|v| LitValue::from_lit($ty, v)),
                // v4.34 on (`conversionFolders`' `UIntN.ofNatLT` entries).
                "ofNatLT" if slean_version::LEAN_MINOR != 33 => {
                    OfNatLT(|v| LitValue::from_lit($ty, v))
                }
                "toNat" => ToNat,
                _ => return None,
            }
        };
    }
    let f = match name_str {
        "Nat.succ" => Unary(N, |a| Lit::Nat(nat(a).add(&Nat::small(1)))),
        "Nat.reprFast" => Unary(N, |a| {
            Lit::Str(
                slean_init::core_data::init::data::repr::nat_repr_fast(nat(a))
                    .as_str()
                    .to_string(),
            )
        }),
        "Nat.add" => First(vec![Binary(N, N, nat_add), left_right_neutral(N, n(0))]),
        "Nat.sub" => First(vec![
            Binary(N, N, nat_sub),
            LeftAnnihilator(N, n(0), n(0)),
            RightNeutral(N, n(0)),
        ]),
        "Nat.mul" => First(vec![
            Binary(N, N, nat_mul),
            left_right_neutral(N, n(1)),
            left_right_annihilator(N, n(0), n(0)),
        ]),
        "Nat.div" => First(vec![
            Binary(N, N, nat_div_l),
            RightNeutral(N, n(1)),
            Shift(&["Nat", "shiftRight"], N, ShiftKind::Div),
        ]),
        "Nat.shiftLeft" => First(vec![Binary(N, N, nat_shl_l), RightNeutral(N, n(0))]),
        "Nat.shiftRight" => First(vec![Binary(N, N, nat_shr_l), RightNeutral(N, n(0))]),
        "Nat.land" => First(vec![
            Binary(N, N, nat_land_l),
            left_right_annihilator(N, n(0), n(0)),
        ]),
        "Nat.lor" => First(vec![Binary(N, N, nat_lor_l), left_right_neutral(N, n(0))]),
        "Nat.xor" => First(vec![Binary(N, N, nat_xor_l), left_right_neutral(N, n(0))]),
        "Nat.pow" => NatPow,
        "Nat.nextPowerOfTwo" => Unary(N, |a| Lit::Nat(nat_next_power_of_two(&nat(a)))),
        "Nat.decEq" => BinaryDecision(N, N, nat_dec_eq),
        "Nat.decLt" => BinaryDecision(N, N, nat_dec_lt),
        "Nat.decLe" => BinaryDecision(N, N, nat_dec_le),
        "Bool.decEq" => BinaryDecision(B, B, lit_eq),
        "String.decEq" => BinaryDecision(S, S, lit_eq),
        "USize.add" => First(vec![
            BinaryUSize(u64::wrapping_add, u32::wrapping_add),
            left_right_neutral_usize(0, 0),
        ]),
        "USize.sub" => First(vec![
            BinaryUSize(u64::wrapping_sub, u32::wrapping_sub),
            RightNeutralUSize(0, 0),
        ]),
        "USize.mul" => First(vec![
            BinaryUSize(u64::wrapping_mul, u32::wrapping_mul),
            left_right_neutral_usize(1, 1),
            left_right_annihilator_usize(0, 0, 0),
            mul_shift_usize(),
        ]),
        "USize.div" => First(vec![
            BinaryUSize(
                |x, y| if y == 0 { 0 } else { x / y },
                |x, y| if y == 0 { 0 } else { x / y },
            ),
            RightNeutralUSize(1, 1),
            DivShiftUSize,
        ]),
        "USize.shiftLeft" => First(vec![
            BinaryUSize(
                |x, y| x.wrapping_shl((y % 64) as u32),
                |x, y| x.wrapping_shl(y % 32),
            ),
            RightNeutralUSize(0, 0),
        ]),
        "USize.shiftRight" => First(vec![
            BinaryUSize(
                |x, y| x.wrapping_shr((y % 64) as u32),
                |x, y| x.wrapping_shr(y % 32),
            ),
            RightNeutralUSize(0, 0),
        ]),
        "USize.land" => First(vec![
            BinaryUSize(|x, y| x & y, |x, y| x & y),
            left_right_annihilator_usize(0, 0, 0),
        ]),
        "USize.lor" => First(vec![
            BinaryUSize(|x, y| x | y, |x, y| x | y),
            left_right_neutral_usize(0, 0),
        ]),
        "USize.xor" => First(vec![
            BinaryUSize(|x, y| x ^ y, |x, y| x ^ y),
            left_right_neutral_usize(0, 0),
        ]),
        "USize.decEq" => BinaryUSizeDecision(|x, y| x == y, |x, y| x == y),
        "USize.decLt" => BinaryUSizeDecision(|x, y| x < y, |x, y| x < y),
        "USize.decLe" => BinaryUSizeDecision(|x, y| x <= y, |x, y| x <= y),
        "USize.ofNat" => OfNat(|v| LitValue::usize(u64ops::of_nat(v))),
        "USize.toNat" => ToNat,
        // A plain conversion in every phase (v4.36's `Folder.charOfNat` waits for the mono phase).
        "Char.ofNat" => OfNat(|v| LitValue::uint32(char_of_nat(v))),
        "List.toArray" => ArrayLiteral,
        "String.append" => First(vec![
            Binary(S, S, |a, b| Lit::Str(s(a) + &s(b))),
            left_right_neutral(S, Lit::Str(String::new())),
        ]),
        "String.length" => Unary(S, |a| Lit::Nat(Nat::from_u64(s(a).chars().count() as u64))),
        "String.push" => Binary(S, Ty::Char, |a, c| {
            let mut st = s(a);
            if let Lit::Char(c) = c {
                st.push(char::from_u32(c).unwrap_or('\0'));
            }
            Lit::Str(st)
        }),
        "Task.get" => TaskGet,
        _ => {
            let (ty_name, _) = name_str.split_once('.')?;
            return Some(match ty_name {
                "UInt8" => uint_arith!(
                    u8ops,
                    U8,
                    U8,
                    &["UInt8", "shiftLeft"],
                    &["UInt8", "shiftRight"]
                ),
                "UInt16" => uint_arith!(
                    u16ops,
                    U16,
                    U16,
                    &["UInt16", "shiftLeft"],
                    &["UInt16", "shiftRight"]
                ),
                "UInt32" => uint_arith!(
                    u32ops,
                    U32,
                    U32,
                    &["UInt32", "shiftLeft"],
                    &["UInt32", "shiftRight"]
                ),
                "UInt64" => uint_arith!(
                    u64ops,
                    U64,
                    U64,
                    &["UInt64", "shiftLeft"],
                    &["UInt64", "shiftRight"]
                ),
                _ => return None,
            });
        }
    };
    Some(f)
}

trait FromLit {
    fn from_lit(ty: Ty, v: &Nat) -> LitValue;
}

impl FromLit for LitValue {
    /// `.uintN (UIntN.ofNat v)`.
    fn from_lit(ty: Ty, v: &Nat) -> LitValue {
        match ty {
            Ty::U8 => LitValue::uint8(u8ops::of_nat(v)),
            Ty::U16 => LitValue::uint16(u16ops::of_nat(v)),
            Ty::U32 => LitValue::uint32(u32ops::of_nat(v)),
            _ => LitValue::uint64(u64ops::of_nat(v)),
        }
    }
}

/// `foldConstants decl`: the folded value and its auxiliary declarations, or `none`.
pub fn fold_constants(m: &mut CompilerM<'_>, decl: LetDecl) -> Res<Option<LArray<CodeDecl>>> {
    let folders = get_folders(m.inner_mut())?;
    apply_folders(m, decl, &folders)
}

/// `folder args |>.run #[]` for a folder that is a Lean closure (`registerFolder`'s): `FolderM`
/// is `StateRefT (Array (CodeDecl .pure)) CompilerM`, so the closure takes the state's reference
/// after the arguments.
fn run_lean_folder(
    m: &mut CompilerM<'_>,
    folder: &Obj,
    args: &LArray<Arg>,
) -> Res<(Option<LetValue>, Vec<CodeDecl>)> {
    use lean_obj::Value as _;
    let aux = lean_obj::monad::LeanRef::<LArray<CodeDecl>>::alloc(LArray::new());
    let r = lean_obj::closure::Closure::from_obj(folder.clone())
        .call(m, vec![args.clone().into_obj(), aux.as_obj().clone()])
        .map_err(Exception::from_obj)?;
    let res = lean_types::Option::<LetValue>::from_obj(r).get().cloned();
    Ok((res, aux.get().iter().cloned().collect()))
}

/// `applyFolders decl folders` (src/Lean/Compiler/LCNF/Simp/ConstantFold.lean): the folder of the
/// constant `decl` applies, a builtin one in Rust and a registered one through its closure.
pub fn apply_folders(
    m: &mut CompilerM<'_>,
    decl: LetDecl,
    folders: &Obj,
) -> Res<Option<LArray<CodeDecl>>> {
    use lean_containers::smap::SMapExt;
    use lean_types::lean::data::s_map::SMap;
    let LetValueView::Const {
        decl_name, args, ..
    } = decl.value().view()
    else {
        return Ok(None);
    };
    let map = SMap::<Name, Obj>::from_obj(folders.clone());
    let Some(folder) = map.find(decl_name).cloned() else {
        return Ok(None);
    };
    let builtins = SMap::<Name, Obj>::from_obj(BUILTIN_FOLDERS.get().clone());
    let is_builtin = builtins.find(decl_name).is_some_and(|b| b.ptr_eq(&folder));
    let rust_folder = if is_builtin {
        name_to_string(decl_name).and_then(|s| builtin_folder(&s))
    } else {
        None
    };
    // v4.33 to v4.35: a name only v4.36's `builtinFolders` has (`builtin_folder_le_4_35` knows
    // none of them) has no folder; the table built here still holds its v4.36 closure.
    if is_builtin && rust_folder.is_none() && slean_version::LEAN_MINOR < 36 {
        return Ok(None);
    }
    let Some(f) = rust_folder else {
        // a registered folder (or a builtin this table does not know): its Lean closure
        let (res, mut aux) = run_lean_folder(m, &folder, args)?;
        let Some(res) = res else {
            return Ok(None);
        };
        let decl = crate::compiler::lcnf::compiler_m_ports::entries::let_decl_update_value(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            decl.clone(),
            res,
        )?;
        aux.push(CodeDecl::r#let(decl));
        return Ok(Some(LArray::from_vec(aux)));
    };
    let args: Vec<Arg> = args.iter().cloned().collect();
    let mut fm = FolderM { m, aux: Vec::new() };
    let Some(res) = run(&mut fm, &f, &args)? else {
        return Ok(None);
    };
    let FolderM { m, mut aux } = fm;
    let decl = crate::compiler::lcnf::compiler_m_ports::entries::let_decl_update_value(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        decl,
        res,
    )?;
    aux.push(CodeDecl::r#let(decl));
    Ok(Some(LArray::from_vec(aux)))
}

/// Port entries of `Lean.Compiler.LCNF.Simp.ConstantFold`.
pub mod entries {
    use super::*;

    /// `foldConstants`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.foldConstants", boxed)]
    pub fn fold_constants(
        m: &mut CompilerM<'_>,
        decl: LetDecl,
    ) -> Result<lean_types::Option<LArray<CodeDecl>>, Exception> {
        Ok(match super::fold_constants(m, decl)? {
            Some(a) => lean_types::Option::some(a),
            None => lean_types::Option::none(),
        })
    }
    #[allow(dead_code)]
    fn _c(c: Closure) -> Closure {
        c
    }
}

/// The dotted string of a name with string components only.
fn name_to_string(n: &Name) -> Option<String> {
    use lean_types::init::prelude::NameView;
    let mut parts = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            _ => return None,
        };
        cur = next;
    }
    parts.reverse();
    Some(parts.join("."))
}

/// `getFolders`, as exported.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getFolders", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_folders_entry(m: &mut lean_types::monad::CoreM<'_>) -> Result<Obj, Exception> {
    get_folders(m)
}

lean_obj::import! {
    pap fn uint_get_lit(match_lit: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_mkUIntInstance___redArg___lam__0___boxed" / 7;
    pap fn uint_mk_lit(lit_value_ctor: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_mkUIntInstance___redArg___lam__1___boxed" / 8;
}

/// `mkUIntInstance`'s lambdas (src/Lean/Compiler/LCNF/Simp/ConstantFold.lean), as entries: the
/// startup UInt `Literal` instances keep paps of them.
pub mod uint_lam_entries {
    use super::*;

    /// `getLit fvarId := do let some (.lit litVal) ← findLetValue? (pu := .pure) fvarId | return none;
    /// return matchLit litVal`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.mkUIntInstance._redArg._lam_0",
        via = "Lean.Compiler.LCNF.CompilerM",
        boxed
    )]
    pub fn get_lit(m: &mut CompilerM<'_>, match_lit: Obj, fvar_id: &Obj) -> Res<Obj> {
        use lean_types::lean::compiler::lcnf::basic::LetValueView;
        let fvar_id = FVarId::from_obj(fvar_id.clone());
        match find_let_value(m, &fvar_id)? {
            Some(v) => match v.view() {
                LetValueView::Lit { value } => {
                    Ok(Closure::from_obj(match_lit).apply(vec![value.clone().into_obj()]))
                }
                _ => Ok(lean_types::Option::<Obj>::none().into_obj()),
            },
            None => Ok(lean_types::Option::<Obj>::none().into_obj()),
        }
    }

    /// `mkLit x := return .lit <| litValueCtor x`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.mkUIntInstance._redArg._lam_1",
        via = "Lean.Compiler.LCNF.Simp.ConstantFold.FolderM",
        boxed
    )]
    pub fn mk_lit(
        _m: &mut lean_types::monad::LcnfFolderM<'_>,
        lit_value_ctor: Obj,
        x: Obj,
    ) -> Res<Obj> {
        let v = LitValue::from_obj(Closure::from_obj(lit_value_ctor).apply(vec![x]));
        Ok(LetValue::lit(v).into_obj())
    }
}

/// `mkUIntInstance matchLit litValueCtor : Literal α` (src/Lean/Compiler/LCNF/Simp/ConstantFold.lean):
/// `getLit` reads a literal let value through `matchLit`, `mkLit` builds one with
/// `litValueCtor`; both native closures of their lambdas (Lean's), as the UInt `Literal`
/// instances built at startup keep them.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.mkUIntInstance", erased = [0], red_arg(x1, x2))]
pub fn mk_uint_instance(match_lit: Obj, lit_value_ctor: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::{Literal, LiteralApi as _};
    Literal::<Obj>::mk(
        uint_get_lit(match_lit).into_obj(),
        uint_mk_lit(lit_value_ctor).into_obj(),
    )
    .into_obj()
}

/// `applyFolders`, as exported.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.applyFolders", boxed)]
pub fn apply_folders_entry(
    m: &mut CompilerM<'_>,
    decl: LetDecl,
    folders: &lean_types::lean::data::s_map::SMap<Name, Obj>,
) -> Result<lean_types::Option<LArray<CodeDecl>>, Exception> {
    use lean_obj::Value as _;
    Ok(match apply_folders(m, decl, folders.as_obj())? {
        Some(a) => lean_types::Option::some(a),
        None => lean_types::Option::none(),
    })
}

// ---------------------------------------------------------------------------------------------
// The module's definitions as entries, in `FolderM` (`StateRefT (Array (CodeDecl .pure))
// CompilerM`, lean-types' `LcnfFolderM`) and `CompilerM`

/// Runs `f` on the Rust `FolderM` over `fm`'s `CompilerM`, then appends the auxiliary
/// declarations it made to `fm`'s state (also when `f` fails: Lean's `StateRefT` keeps them).
fn with_folder<R>(
    fm: &mut lean_types::monad::LcnfFolderM<'_>,
    f: impl FnOnce(&mut FolderM<'_, '_>) -> Res<R>,
) -> Res<R> {
    let mut inner = FolderM {
        m: fm.inner_mut(),
        aux: Vec::new(),
    };
    let r = f(&mut inner);
    let aux = std::mem::take(&mut inner.aux);
    if !aux.is_empty() {
        fm.state().update(|s| {
            let mut v: Vec<CodeDecl> = s.iter().cloned().collect();
            v.extend(aux);
            LArray::from_vec(v)
        });
    }
    r
}

/// `mkAuxLetDecl e prefixName`: the declaration recorded in the state, its variable returned.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.mkAuxLetDecl", boxed)]
pub fn mk_aux_let_decl_entry(
    fm: &mut lean_types::monad::LcnfFolderM<'_>,
    e: LetValue,
    prefix_name: Name,
) -> Res<FVarId> {
    let decl = crate::compiler::lcnf::infer_type::mk_aux_let_decl(
        fm.inner_mut(),
        Purity::Pure,
        e,
        prefix_name,
    )?;
    let f = decl.fvar_id().clone();
    fm.state().update(|s| {
        let mut v: Vec<CodeDecl> = s.iter().cloned().collect();
        v.push(CodeDecl::r#let(decl));
        LArray::from_vec(v)
    });
    Ok(f)
}

/// `mkAuxLit x prefixName` (`[Literal α]`): `mkLit x` through the instance, then `mkAuxLetDecl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.mkAuxLit", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn mk_aux_lit_entry(
    fm: &mut lean_types::monad::LcnfFolderM<'_>,
    inst: lean_types::lean::compiler::lcnf::simp::constant_fold::Literal<Obj>,
    x: Obj,
    prefix_name: Name,
) -> Res<FVarId> {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::LiteralApi as _;
    let lit = Closure::cast_ref(inst.mk_lit())
        .call(fm, vec![x])
        .map_err(Exception::from_obj)?;
    mk_aux_let_decl_entry(fm, LetValue::from_obj(lit), prefix_name)
}

/// `getNatLit fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getNatLit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_nat_lit_entry(m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Res<lean_types::Option<Nat>> {
    Ok(lean_types::Option::from_option(get_nat_lit(m, fvar_id)?))
}

/// `mkNatLit n`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.mkNatLit",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn mk_nat_lit_entry(_fm: &mut lean_types::monad::LcnfFolderM<'_>, n: Nat) -> Res<LetValue> {
    Ok(LetValue::lit(LitValue::nat(n)))
}

/// `getStringLit fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getStringLit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_string_lit_entry(
    m: &mut CompilerM<'_>,
    fvar_id: &FVarId,
) -> Res<lean_types::Option<LString>> {
    Ok(lean_types::Option::from_option(
        match get_lit(m, Ty::Str, fvar_id)? {
            Some(Lit::Str(s)) => Some(LString::new(&s)),
            _ => None,
        },
    ))
}

/// `mkStringLit s`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.mkStringLit",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn mk_string_lit_entry(
    _fm: &mut lean_types::monad::LcnfFolderM<'_>,
    s: LString,
) -> Res<LetValue> {
    Ok(LetValue::lit(LitValue::str(s)))
}

/// `getBoolLit fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getBoolLit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_bool_lit_entry(
    m: &mut CompilerM<'_>,
    fvar_id: &FVarId,
) -> Res<lean_types::Option<lean_types::Boxed<bool>>> {
    Ok(lean_types::Option::from_option(
        match get_lit(m, Ty::Bool, fvar_id)? {
            Some(Lit::Bool(b)) => Some(lean_types::Boxed::new(b)),
            _ => None,
        },
    ))
}

/// `mkBoolLit b`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.mkBoolLit",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn mk_bool_lit_entry(_fm: &mut lean_types::monad::LcnfFolderM<'_>, b: bool) -> Res<LetValue> {
    Ok(LetValue::r#const(
        name(&["Bool", if b { "true" } else { "false" }]),
        lean_types::List::nil(),
        LArray::new(),
    ))
}

/// `getCharLit fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getCharLit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_char_lit_entry(
    m: &mut CompilerM<'_>,
    fvar_id: &FVarId,
) -> Res<lean_types::Option<lean_types::Boxed<u32>>> {
    Ok(lean_types::Option::from_option(
        match get_lit(m, Ty::Char, fvar_id)? {
            Some(Lit::Char(c)) => Some(lean_types::Boxed::new(c)),
            _ => None,
        },
    ))
}

/// `mkCharLit c`: `Char.ofNat` of a natural literal before the mono phase, else the `UInt32`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.mkCharLit", boxed)]
pub fn mk_char_lit_entry(fm: &mut lean_types::monad::LcnfFolderM<'_>, c: char) -> Res<LetValue> {
    with_folder(fm, |f| f.mk_lit(Lit::Char(c as u32)))
}

/// `getUSizeLit fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getUSizeLit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_usize_lit_entry(
    m: &mut CompilerM<'_>,
    fvar_id: &FVarId,
) -> Res<lean_types::Option<lean_types::Boxed<u64>>> {
    Ok(lean_types::Option::from_option(
        get_usize_lit(m, fvar_id)?.map(lean_types::Boxed::new),
    ))
}

/// `mkUSizeLit x`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.mkUSizeLit",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn mk_usize_lit_entry(_m: &mut CompilerM<'_>, x: u64) -> Res<LetValue> {
    Ok(mk_usize_lit(x))
}

/// `getPseudoListLiteral fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.getPseudoListLiteral", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn get_pseudo_list_literal_entry(
    m: &mut CompilerM<'_>,
    fvar_id: FVarId,
) -> Res<
    lean_types::Option<lean_types::Prod<lean_types::List<FVarId>, lean_types::Prod<Expr, Level>>>,
> {
    Ok(lean_types::Option::from_option(
        get_pseudo_list_literal(m, fvar_id)?.map(|(ids, typ, lvl)| {
            lean_types::Prod::new(
                lean_types::List::from_vec(ids),
                lean_types::Prod::new(typ, lvl),
            )
        }),
    ))
}

/// `getPseudoListLiteral.go fvarId fvarIds`: the chain from `fvarId`, after the elements
/// `fvarIds` (in reverse) already read.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getPseudoListLiteral.go", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn get_pseudo_list_literal_go_entry(
    m: &mut CompilerM<'_>,
    fvar_id: FVarId,
    fvar_ids: lean_types::List<FVarId>,
) -> Res<
    lean_types::Option<lean_types::Prod<lean_types::List<FVarId>, lean_types::Prod<Expr, Level>>>,
> {
    let mut prefix: Vec<FVarId> = fvar_ids.iter().cloned().collect();
    prefix.reverse();
    Ok(lean_types::Option::from_option(
        get_pseudo_list_literal(m, fvar_id)?.map(|(ids, typ, lvl)| {
            prefix.extend(ids);
            lean_types::Prod::new(
                lean_types::List::from_vec(prefix),
                lean_types::Prod::new(typ, lvl),
            )
        }),
    ))
}

/// `mkPseudoArrayLiteral elements typ typLevel`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.mkPseudoArrayLiteral", boxed)]
pub fn mk_pseudo_array_literal_entry(
    fm: &mut lean_types::monad::LcnfFolderM<'_>,
    elements: &LArray<FVarId>,
    typ: Expr,
    typ_level: Level,
) -> Res<LetValue> {
    let els: Vec<FVarId> = elements.iter().cloned().collect();
    with_folder(fm, |f| mk_pseudo_array_literal(f, &els, typ, typ_level))
}

/// `foldArrayLiteral args`: `List.toArray` of a list literal as `Array.push`es.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.foldArrayLiteral", boxed)]
pub fn fold_array_literal_entry(
    fm: &mut lean_types::monad::LcnfFolderM<'_>,
    args: &LArray<Arg>,
) -> Res<lean_types::Option<LetValue>> {
    let args: Vec<Arg> = args.iter().cloned().collect();
    let [_, a] = args.as_slice() else {
        return Ok(lean_types::Option::none());
    };
    let Some(f) = fvar_arg(a) else {
        return Ok(lean_types::Option::none());
    };
    let Some((list, typ, level)) = get_pseudo_list_literal(fm.inner_mut(), f)? else {
        return Ok(lean_types::Option::none());
    };
    let lit = with_folder(fm, |fl| mk_pseudo_array_literal(fl, &list, typ, level))?;
    Ok(lean_types::Option::some(lit))
}

/// `Folder.first folders args`: the first folder's result that is not `none`, the state restored
/// after each that is.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.first", boxed)]
pub fn folder_first_entry(
    fm: &mut lean_types::monad::LcnfFolderM<'_>,
    folders: &LArray<Obj>,
    args: LArray<Arg>,
) -> Res<lean_types::Option<LetValue>> {
    use lean_obj::Value as _;
    let backup = fm.get_state();
    for folder in folders.iter() {
        let r = Closure::cast_ref(folder)
            .call(fm, vec![args.clone().into_obj()])
            .map_err(Exception::from_obj)?;
        let r = lean_types::Option::<LetValue>::from_obj(r);
        if r.get().is_some() {
            return Ok(r);
        }
        let b = backup.clone();
        fm.state().update(|_| b);
    }
    Ok(lean_types::Option::none())
}

// ----- the `Folder` combinators, generic over their `Literal` and `BEq` dictionaries

use lean_obj::Value as _;

type FolderH<'a> = lean_types::monad::LcnfFolderM<'a>;
type LiteralD = lean_types::lean::compiler::lcnf::simp::constant_fold::Literal<Obj>;
type FOpt = Res<lean_types::Option<LetValue>>;

fn fnone() -> FOpt {
    Ok(lean_types::Option::none())
}

fn fsome(v: LetValue) -> FOpt {
    Ok(lean_types::Option::some(v))
}

/// `getLit fvarId` through a `Literal` dictionary (a `CompilerM` action).
fn get_lit_d(fm: &mut FolderH<'_>, inst: &LiteralD, f: &FVarId) -> Res<Option<Obj>> {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::LiteralApi as _;
    let r = Closure::cast_ref(inst.get_lit())
        .call(fm.inner_mut(), vec![f.clone().into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(lean_types::Option::<Obj>::from_obj(r).get().cloned())
}

/// `mkLit x` through a `Literal` dictionary (a `FolderM` action).
fn mk_lit_d(fm: &mut FolderH<'_>, inst: &LiteralD, x: Obj) -> Res<LetValue> {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::LiteralApi as _;
    let r = Closure::cast_ref(inst.mk_lit())
        .call(fm, vec![x])
        .map_err(Exception::from_obj)?;
    Ok(LetValue::from_obj(r))
}

/// `a == b` through a `BEq` dictionary.
fn beq_d(inst: &lean_types::init::prelude::BEq<Obj>, a: &Obj, b: &Obj) -> bool {
    use lean_obj::Value as _;
    use lean_types::init::prelude::BEqApi as _;
    Closure::cast_ref(inst.beq())
        .apply2(a.clone(), b.clone())
        .unbox()
        == Some(1)
}

fn arg_list(args: &LArray<Arg>) -> Vec<Arg> {
    args.iter().cloned().collect()
}

/// `#[.fvar a, .fvar b]`.
fn two_fvars(args: &LArray<Arg>) -> Option<(FVarId, FVarId)> {
    match arg_list(args).as_slice() {
        [a, b] => Some((fvar_arg(a)?, fvar_arg(b)?)),
        _ => None,
    }
}

/// `#[.fvar a]`.
fn one_fvar(args: &LArray<Arg>) -> Option<FVarId> {
    match arg_list(args).as_slice() {
        [a] => fvar_arg(a),
        _ => None,
    }
}

/// `assert! c` (the module's `panic!` message), then on.
fn folder_assert(c: bool, what: &str) {
    if !c {
        let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
        let _ = slean_init::core_data::init::prelude::panic(
            &none,
            LString::new(&format!("assertion violation: {what}\n  ")),
        );
    }
}

fn boxed_u64(x: u64) -> Obj {
    lean_obj::Value::into_obj(lean_types::Boxed::new(x))
}

fn boxed_u32(x: u32) -> Obj {
    lean_obj::Value::into_obj(lean_types::Boxed::new(x))
}

fn unbox_u64(o: Obj) -> u64 {
    lean_types::Boxed::<u64>::from_obj(o).get()
}

fn unbox_u32(o: Obj) -> u32 {
    lean_types::Boxed::<u32>::from_obj(o).get()
}

/// A `Decidable` result's `decide`.
fn decide(o: Obj) -> bool {
    o.unbox() == Some(1)
}

/// `.const (Decidable.isTrue | Decidable.isFalse) [] #[.erased, .erased]` before the mono phase,
/// else the `Bool` literal.
fn decision_value(fm: &mut FolderH<'_>, b: bool) -> FOpt {
    if phase_lt_mono(fm.inner_mut())? {
        let c = if b { "isTrue" } else { "isFalse" };
        return fsome(LetValue::r#const(
            name(&["Decidable", c]),
            lean_types::List::nil(),
            LArray::from_vec(vec![Arg::erased(), Arg::erased()]),
        ));
    }
    fsome(mk_bool_lit_entry(fm, b)?)
}

/// `Folder.mkUnary folder args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkUnary", erased = [0, 1], monad = LcnfFolderM, boxed, red_arg(x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn folder_mk_unary(
    fm: &mut FolderH<'_>,
    inst_a: LiteralD,
    inst_b: LiteralD,
    folder: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some(f) = one_fvar(args) else {
        return fnone();
    };
    let Some(a) = get_lit_d(fm, &inst_a, &f)? else {
        return fnone();
    };
    let res = Closure::from_obj(folder).apply1(a);
    fsome(mk_lit_d(fm, &inst_b, res)?)
}

/// `Folder.mkBinary folder args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkBinary", erased = [0, 1, 2], monad = LcnfFolderM, boxed, red_arg(x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn folder_mk_binary(
    fm: &mut FolderH<'_>,
    inst_a: LiteralD,
    inst_b: LiteralD,
    inst_c: LiteralD,
    folder: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a1) = get_lit_d(fm, &inst_a, &f1)? else {
        return fnone();
    };
    let Some(a2) = get_lit_d(fm, &inst_b, &f2)? else {
        return fnone();
    };
    let res = Closure::from_obj(folder).apply2(a1, a2);
    fsome(mk_lit_d(fm, &inst_c, res)?)
}

/// `Folder.mkBinaryDecisionProcedure folder args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkBinaryDecisionProcedure", erased = [0, 1, 4], monad = LcnfFolderM, boxed, red_arg(x2, x3, x5, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_mk_binary_decision_procedure(
    fm: &mut FolderH<'_>,
    inst_a: LiteralD,
    inst_b: LiteralD,
    folder: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a1) = get_lit_d(fm, &inst_a, &f1)? else {
        return fnone();
    };
    let Some(a2) = get_lit_d(fm, &inst_b, &f2)? else {
        return fnone();
    };
    let result = decide(Closure::from_obj(folder).apply2(a1, a2));
    decision_value(fm, result)
}

/// `Folder.mkBinaryUSizeDecisionProcedure f64 f32 args`: both interpretations must agree.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkBinaryUSizeDecisionProcedure", erased = [0, 1], monad = LcnfFolderM, boxed, red_arg(x2, x3, x4 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn folder_mk_binary_usize_decision_procedure(
    fm: &mut FolderH<'_>,
    f64: Obj,
    f32: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((v1, v2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a1) = get_usize_lit(fm.inner_mut(), &v1)? else {
        return fnone();
    };
    let Some(a2) = get_usize_lit(fm.inner_mut(), &v2)? else {
        return fnone();
    };
    let r64 = decide(Closure::from_obj(f64).apply2(boxed_u64(a1), boxed_u64(a2)));
    let r32 = decide(Closure::from_obj(f32).apply2(boxed_u32(a1 as u32), boxed_u32(a2 as u32)));
    if r64 != r32 {
        return fnone();
    }
    decision_value(fm, r64)
}

/// `Folder.mkBinaryUSize f64 f32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkBinaryUSize", monad = LcnfFolderM, boxed, red_arg(x0, x1, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn folder_mk_binary_usize(
    fm: &mut FolderH<'_>,
    f64: Obj,
    f32: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((v1, v2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a1) = get_usize_lit(fm.inner_mut(), &v1)? else {
        return fnone();
    };
    let Some(a2) = get_usize_lit(fm.inner_mut(), &v2)? else {
        return fnone();
    };
    let r64 = unbox_u64(Closure::from_obj(f64).apply2(boxed_u64(a1), boxed_u64(a2)));
    let r32 = unbox_u32(Closure::from_obj(f32).apply2(boxed_u32(a1 as u32), boxed_u32(a2 as u32)));
    // v4.36 compares the 32-bit result with the 64-bit one's low bits; before, the 64-bit result
    // with the 32-bit one widened (a 64-bit result past 32 bits does not fold).
    let differ = if slean_version::LEAN_MINOR >= 36 {
        r64 as u32 != r32
    } else {
        u64::from(r32) != r64
    };
    if differ {
        return fnone();
    }
    fsome(mk_usize_lit(r64))
}

/// `Folder.mkUnaryUSize f64 f32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkUnaryUSize", monad = LcnfFolderM, boxed, red_arg(x0, x1, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn folder_mk_unary_usize(fm: &mut FolderH<'_>, f64: Obj, f32: Obj, args: &LArray<Arg>) -> FOpt {
    let Some(v) = one_fvar(args) else {
        return fnone();
    };
    let Some(a) = get_usize_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    let r64 = unbox_u64(Closure::from_obj(f64).apply1(boxed_u64(a)));
    let r32 = unbox_u32(Closure::from_obj(f32).apply1(boxed_u32(a as u32)));
    if r64 as u32 != r32 {
        return fnone();
    }
    fsome(mk_usize_lit(r64))
}

/// `Folder.mkUnaryToUSize f64 f32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkUnaryToUSize", erased = [0], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn folder_mk_unary_to_usize(
    fm: &mut FolderH<'_>,
    inst_a: LiteralD,
    f64: Obj,
    f32: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some(v) = one_fvar(args) else {
        return fnone();
    };
    let Some(a) = get_lit_d(fm, &inst_a, &v)? else {
        return fnone();
    };
    let r64 = unbox_u64(Closure::from_obj(f64).apply1(a.clone()));
    let r32 = unbox_u32(Closure::from_obj(f32).apply1(a));
    if r64 as u32 != r32 {
        return fnone();
    }
    fsome(mk_usize_lit(r64))
}

/// `Folder.mkUnaryOfUSize f64 f32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mkUnaryOfUSize", erased = [0], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn folder_mk_unary_of_usize(
    fm: &mut FolderH<'_>,
    inst_b: LiteralD,
    beq_b: lean_types::init::prelude::BEq<Obj>,
    f64: Obj,
    f32: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some(v) = one_fvar(args) else {
        return fnone();
    };
    let Some(a) = get_usize_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    let r64 = Closure::from_obj(f64).apply1(boxed_u64(a));
    let r32 = Closure::from_obj(f32).apply1(boxed_u32(a as u32));
    if !beq_d(&beq_b, &r64, &r32) {
        return fnone();
    }
    fsome(mk_lit_d(fm, &inst_b, r64)?)
}

/// `Folder.leftNeutralUSize n64 n32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftNeutralUSize", monad = LcnfFolderM, boxed, red_arg(x0, x1, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn folder_left_neutral_usize(
    fm: &mut FolderH<'_>,
    n64: u64,
    n32: u32,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a) = get_usize_lit(fm.inner_mut(), &f1)? else {
        return fnone();
    };
    if !(a == n64 && a as u32 == n32) {
        return fnone();
    }
    fsome(LetValue::fvar(f2, LArray::new()))
}

/// `Folder.rightNeutralUSize n64 n32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightNeutralUSize", monad = LcnfFolderM, boxed, red_arg(x0, x1, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn folder_right_neutral_usize(
    fm: &mut FolderH<'_>,
    n64: u64,
    n32: u32,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a) = get_usize_lit(fm.inner_mut(), &f2)? else {
        return fnone();
    };
    if !(a == n64 && a as u32 == n32) {
        return fnone();
    }
    fsome(LetValue::fvar(f1, LArray::new()))
}

/// `Folder.leftAnnihilatorUSize a64 a32 zero64 zero32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftAnnihilatorUSize", monad = LcnfFolderM, boxed)]
pub fn folder_left_annihilator_usize(
    fm: &mut FolderH<'_>,
    a64: u64,
    a32: u32,
    zero64: u64,
    zero32: u32,
    args: &LArray<Arg>,
) -> FOpt {
    let v = match arg_list(args).as_slice() {
        [a, _] => fvar_arg(a),
        _ => None,
    };
    let Some(v) = v else { return fnone() };
    let Some(a) = get_usize_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    if !(a == a64 && a as u32 == a32) {
        return fnone();
    }
    folder_assert(zero64 as u32 == zero32, "zero64.toUInt32 == zero32");
    fsome(mk_usize_lit(zero64))
}

/// `Folder.rightAnnihilatorUSize a64 a32 zero64 zero32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightAnnihilatorUSize", monad = LcnfFolderM, boxed)]
pub fn folder_right_annihilator_usize(
    fm: &mut FolderH<'_>,
    a64: u64,
    a32: u32,
    zero64: u64,
    zero32: u32,
    args: &LArray<Arg>,
) -> FOpt {
    let v = match arg_list(args).as_slice() {
        [_, a] => fvar_arg(a),
        _ => None,
    };
    let Some(v) = v else { return fnone() };
    let Some(a) = get_usize_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    if !(a == a64 && a as u32 == a32) {
        return fnone();
    }
    folder_assert(zero64 as u32 == zero32, "zero64.toUInt32 == zero32");
    fsome(mk_usize_lit(zero64))
}

/// `Folder.leftNeutral neutral op args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftNeutral", erased = [0, 5], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_left_neutral(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    neutral: Obj,
    _op: &Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a) = get_lit_d(fm, &inst, &f1)? else {
        return fnone();
    };
    if !beq_d(&beq, &a, &neutral) {
        return fnone();
    }
    fsome(LetValue::fvar(f2, LArray::new()))
}

/// `Folder.rightNeutral neutral op args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightNeutral", erased = [0, 5], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_right_neutral(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    neutral: Obj,
    _op: &Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    let Some(a) = get_lit_d(fm, &inst, &f2)? else {
        return fnone();
    };
    if !beq_d(&beq, &a, &neutral) {
        return fnone();
    }
    fsome(LetValue::fvar(f1, LArray::new()))
}

/// `Folder.leftAnnihilator annihilator zero op args`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftAnnihilator", erased = [0, 1, 2, 9], monad = LcnfFolderM, boxed, red_arg(x3, x4, x5, x6, x7, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, void), red_arg_boxed)]
pub fn folder_left_annihilator(
    fm: &mut FolderH<'_>,
    inst_a: LiteralD,
    beq_a: lean_types::init::prelude::BEq<Obj>,
    inst_c: LiteralD,
    annihilator: Obj,
    zero: Obj,
    _op: &Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let v = match arg_list(args).as_slice() {
        [a, _] => fvar_arg(a),
        _ => None,
    };
    let Some(v) = v else { return fnone() };
    let Some(a) = get_lit_d(fm, &inst_a, &v)? else {
        return fnone();
    };
    if !beq_d(&beq_a, &a, &annihilator) {
        return fnone();
    }
    fsome(mk_lit_d(fm, &inst_c, zero)?)
}

/// `Folder.rightAnnihilator annihilator zero op args`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightAnnihilator", erased = [0, 1, 2, 9], monad = LcnfFolderM, boxed, red_arg(x3, x4, x5, x6, x7, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, void), red_arg_boxed)]
pub fn folder_right_annihilator(
    fm: &mut FolderH<'_>,
    inst_b: LiteralD,
    beq_b: lean_types::init::prelude::BEq<Obj>,
    inst_c: LiteralD,
    annihilator: Obj,
    zero: Obj,
    _op: &Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let v = match arg_list(args).as_slice() {
        [_, a] => fvar_arg(a),
        _ => None,
    };
    let Some(v) = v else { return fnone() };
    let Some(a) = get_lit_d(fm, &inst_b, &v)? else {
        return fnone();
    };
    if !beq_d(&beq_b, &a, &annihilator) {
        return fnone();
    }
    fsome(mk_lit_d(fm, &inst_c, zero)?)
}

/// `Folder.sameArg zero op args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.sameArg", erased = [0, 1, 5], monad = LcnfFolderM, boxed, red_arg(x2, x3, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_same_arg(
    fm: &mut FolderH<'_>,
    inst_c: LiteralD,
    zero: Obj,
    _op: &Obj,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    if f1 != f2 {
        return fnone();
    }
    fsome(mk_lit_d(fm, &inst_c, zero)?)
}

/// `Folder.sameArgUSize zero64 zero32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.sameArgUSize", monad = LcnfFolderM, boxed)]
pub fn folder_same_arg_usize(
    _fm: &mut FolderH<'_>,
    zero64: u64,
    zero32: u32,
    args: &LArray<Arg>,
) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    if f1 != f2 {
        return fnone();
    }
    folder_assert(zero64 as u32 == zero32, "zero64.toUInt32 == zero32");
    fsome(mk_usize_lit(zero64))
}

/// `Folder.idempotent op args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.idempotent", erased = [0, 2], monad = LcnfFolderM, boxed, red_arg(x3 borrowed, void), red_arg_boxed)]
pub fn folder_idempotent(_fm: &mut FolderH<'_>, _op: &Obj, args: &LArray<Arg>) -> FOpt {
    let Some((f1, f2)) = two_fvars(args) else {
        return fnone();
    };
    if f1 != f2 {
        return fnone();
    }
    fsome(LetValue::fvar(f1, LArray::new()))
}

/// `Folder.divShift` / `mulRhsShift` / `mulLhsShift`: `lit` (at `lit_left`'s side) a power of two,
/// the other argument shifted by its exponent.
#[allow(clippy::too_many_arguments)]
fn folder_shift(
    fm: &mut FolderH<'_>,
    inst: &LiteralD,
    beq: &lean_types::init::prelude::BEq<Obj>,
    shift: Name,
    pow2: Obj,
    log2: Obj,
    args: &LArray<Arg>,
    lit_left: bool,
) -> FOpt {
    if crate::compiler::lcnf::phase_ext::get_decl_q(fm.inner_mut(), shift.clone())?
        .get()
        .is_none()
    {
        return fnone();
    }
    let (other, v) = match arg_list(args).as_slice() {
        [a, b] if lit_left => (b.clone(), fvar_arg(a)),
        [a, b] => (a.clone(), fvar_arg(b)),
        _ => return fnone(),
    };
    let Some(v) = v else { return fnone() };
    let Some(lit) = get_lit_d(fm, inst, &v)? else {
        return fnone();
    };
    let exponent = Closure::from_obj(log2).apply1(lit.clone());
    let p = Closure::from_obj(pow2).apply1(exponent.clone());
    if !beq_d(beq, &p, &lit) {
        return fnone();
    }
    let lit_value = mk_lit_d(fm, inst, exponent)?;
    let shift_lit = mk_aux_let_decl_entry(fm, lit_value, name(&["_x"]))?;
    fsome(LetValue::r#const(
        shift,
        lean_types::List::nil(),
        LArray::from_vec(vec![other, Arg::fvar(shift_lit)]),
    ))
}

/// `Folder.divShift shiftRight pow2 log2 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.divShift", erased = [0], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_div_shift(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    shift_right: Name,
    pow2: Obj,
    log2: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    folder_shift(fm, &inst, &beq, shift_right, pow2, log2, args, false)
}

/// `Folder.mulRhsShift shiftLeft pow2 log2 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mulRhsShift", erased = [0], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_mul_rhs_shift(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    shift_left: Name,
    pow2: Obj,
    log2: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    folder_shift(fm, &inst, &beq, shift_left, pow2, log2, args, false)
}

/// `Folder.mulLhsShift shiftLeft pow2 log2 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mulLhsShift", erased = [0], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_mul_lhs_shift(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    shift_left: Name,
    pow2: Obj,
    log2: Obj,
    args: &LArray<Arg>,
) -> FOpt {
    folder_shift(fm, &inst, &beq, shift_left, pow2, log2, args, true)
}

/// `getUSizePow2Exponent? x`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getUSizePow2Exponent?",
    boxed
)]
pub fn get_usize_pow2_exponent_q_entry(x: u64) -> lean_types::Option<lean_types::Boxed<u64>> {
    lean_types::Option::from_option(usize_pow2_exponent(x).map(lean_types::Boxed::new))
}

/// `Folder.divShiftUSize` / `mulRhsShiftUSize` / `mulLhsShiftUSize`.
fn folder_shift_usize(
    fm: &mut FolderH<'_>,
    shift: &[&str],
    args: &LArray<Arg>,
    lit_left: bool,
) -> FOpt {
    let shift = name(shift);
    if crate::compiler::lcnf::phase_ext::get_decl_q(fm.inner_mut(), shift.clone())?
        .get()
        .is_none()
    {
        return fnone();
    }
    let (other, v) = match arg_list(args).as_slice() {
        [a, b] if lit_left => (b.clone(), fvar_arg(a)),
        [a, b] => (a.clone(), fvar_arg(b)),
        _ => return fnone(),
    };
    let Some(v) = v else { return fnone() };
    let Some(lit) = get_usize_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    let Some(exponent) = usize_pow2_exponent(lit) else {
        return fnone();
    };
    let shift_lit = mk_aux_let_decl_entry(fm, mk_usize_lit(exponent), name(&["_x"]))?;
    fsome(LetValue::r#const(
        shift,
        lean_types::List::nil(),
        LArray::from_vec(vec![other, Arg::fvar(shift_lit)]),
    ))
}

/// `Folder.divShiftUSize args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.divShiftUSize", monad = LcnfFolderM, boxed)]
pub fn folder_div_shift_usize(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    folder_shift_usize(fm, &["USize", "shiftRight"], args, false)
}

/// `Folder.mulRhsShiftUSize args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mulRhsShiftUSize", monad = LcnfFolderM, boxed)]
pub fn folder_mul_rhs_shift_usize(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    folder_shift_usize(fm, &["USize", "shiftLeft"], args, false)
}

/// `Folder.mulLhsShiftUSize args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mulLhsShiftUSize", monad = LcnfFolderM, boxed)]
pub fn folder_mul_lhs_shift_usize(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    folder_shift_usize(fm, &["USize", "shiftLeft"], args, true)
}

/// `Folder.first` over two Rust folders: the state restored after a `none`.
fn first2(
    fm: &mut FolderH<'_>,
    a: impl FnOnce(&mut FolderH<'_>) -> FOpt,
    b: impl FnOnce(&mut FolderH<'_>) -> FOpt,
) -> FOpt {
    let backup = fm.get_state();
    let r = a(fm)?;
    if r.get().is_some() {
        return Ok(r);
    }
    let b1 = backup.clone();
    fm.state().update(|_| b1);
    let r = b(fm)?;
    if r.get().is_some() {
        return Ok(r);
    }
    fm.state().update(|_| backup);
    fnone()
}

/// `Folder.leftRightNeutral neutral op args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightNeutral", erased = [0, 5, 6], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x7, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn folder_left_right_neutral(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    neutral: Obj,
    op: Obj,
    args: LArray<Arg>,
) -> FOpt {
    let (i2, b2, n2, o2) = (inst.clone(), beq.clone(), neutral.clone(), op.clone());
    first2(
        fm,
        |fm| folder_left_neutral(fm, inst, beq, neutral, &op, &args),
        |fm| folder_right_neutral(fm, i2, b2, n2, &o2, &args),
    )
}

/// `Folder.leftRightNeutralUSize n64 n32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightNeutralUSize", monad = LcnfFolderM, boxed)]
pub fn folder_left_right_neutral_usize(
    fm: &mut FolderH<'_>,
    n64: u64,
    n32: u32,
    args: LArray<Arg>,
) -> FOpt {
    first2(
        fm,
        |fm| folder_left_neutral_usize(fm, n64, n32, &args),
        |fm| folder_right_neutral_usize(fm, n64, n32, &args),
    )
}

/// `Folder.leftRightAnnihilator annihilator zero op args`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightAnnihilator", erased = [0, 6, 7], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x5, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn folder_left_right_annihilator(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    annihilator: Obj,
    zero: Obj,
    op: Obj,
    args: LArray<Arg>,
) -> FOpt {
    let (i2, b2, a2, z2, o2) = (
        inst.clone(),
        beq.clone(),
        annihilator.clone(),
        zero.clone(),
        op.clone(),
    );
    let i3 = inst.clone();
    let i4 = inst.clone();
    first2(
        fm,
        |fm| folder_left_annihilator(fm, inst, beq, i3, annihilator, zero, &op, &args),
        |fm| folder_right_annihilator(fm, i2, b2, i4, a2, z2, &o2, &args),
    )
}

/// `Folder.leftRightAnnihilatorUSize a64 a32 zero64 zero32 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightAnnihilatorUSize", monad = LcnfFolderM, boxed)]
pub fn folder_left_right_annihilator_usize(
    fm: &mut FolderH<'_>,
    a64: u64,
    a32: u32,
    zero64: u64,
    zero32: u32,
    args: LArray<Arg>,
) -> FOpt {
    first2(
        fm,
        |fm| folder_left_annihilator_usize(fm, a64, a32, zero64, zero32, &args),
        |fm| folder_right_annihilator_usize(fm, a64, a32, zero64, zero32, &args),
    )
}

/// `Folder.mulShift shiftLeft pow2 log2 args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mulShift", erased = [0], monad = LcnfFolderM, boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn folder_mul_shift(
    fm: &mut FolderH<'_>,
    inst: LiteralD,
    beq: lean_types::init::prelude::BEq<Obj>,
    shift_left: Name,
    pow2: Obj,
    log2: Obj,
    args: LArray<Arg>,
) -> FOpt {
    let (i2, b2, s2, p2, l2) = (
        inst.clone(),
        beq.clone(),
        shift_left.clone(),
        pow2.clone(),
        log2.clone(),
    );
    first2(
        fm,
        |fm| folder_mul_lhs_shift(fm, inst, beq, shift_left, pow2, log2, &args),
        |fm| folder_mul_rhs_shift(fm, i2, b2, s2, p2, l2, &args),
    )
}

/// `Folder.mulShiftUSize args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.mulShiftUSize", monad = LcnfFolderM, boxed)]
pub fn folder_mul_shift_usize(fm: &mut FolderH<'_>, args: LArray<Arg>) -> FOpt {
    first2(
        fm,
        |fm| folder_mul_lhs_shift_usize(fm, &args),
        |fm| folder_mul_rhs_shift_usize(fm, &args),
    )
}

// ----- the specific folders

/// A builtin folder of the Rust interpreter above, run on `fm` (its auxiliary declarations into the
/// state).
fn run_builtin(fm: &mut FolderH<'_>, f: &F, args: &LArray<Arg>) -> FOpt {
    let args = arg_list(args);
    Ok(lean_types::Option::from_option(with_folder(fm, |fl| {
        run(fl, f, &args)
    })?))
}

/// `foldNatPow args`: `a ^ b` for literals with `b < natPowThreshold`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.foldNatPow", monad = LcnfFolderM, boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn fold_nat_pow_entry(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    run_builtin(fm, &F::NatPow, args)
}

/// `Folder.ofNat f args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.ofNat", monad = LcnfFolderM, boxed, red_arg(x0, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn folder_of_nat(fm: &mut FolderH<'_>, f: Obj, args: &LArray<Arg>) -> FOpt {
    let Some(v) = one_fvar(args) else {
        return fnone();
    };
    let Some(n) = get_nat_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    let lit = LitValue::from_obj(Closure::from_obj(f).apply1(n.into_obj()));
    fsome(LetValue::lit(lit))
}

/// `Folder.ofNatLT f args` (the bound's proof carries nothing).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.ofNatLT", monad = LcnfFolderM, boxed, red_arg(x0, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn folder_of_nat_lt(fm: &mut FolderH<'_>, f: Obj, args: &LArray<Arg>) -> FOpt {
    let v = match arg_list(args).as_slice() {
        [a, _] => fvar_arg(a),
        _ => None,
    };
    let Some(v) = v else { return fnone() };
    let Some(n) = get_nat_lit(fm.inner_mut(), &v)? else {
        return fnone();
    };
    let lit = LitValue::from_obj(Closure::from_obj(f).apply1(n.into_obj()));
    fsome(LetValue::lit(lit))
}

/// `Folder.charOfNat args` (from the mono phase on).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.charOfNat", monad = LcnfFolderM, boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn folder_char_of_nat(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    run_builtin(fm, &F::CharOfNat, args)
}

/// `Folder.toNat args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.toNat", monad = LcnfFolderM, boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn folder_to_nat(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    run_builtin(fm, &F::ToNat, args)
}

/// `Folder.getObjTagNat args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.getObjTagNat", monad = LcnfFolderM, boxed, red_arg(x0 borrowed, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn folder_get_obj_tag_nat(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    run_builtin(fm, &F::GetObjTagNat, args)
}

/// `Folder.natCtorIdx args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.natCtorIdx", monad = LcnfFolderM, boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn folder_nat_ctor_idx(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    run_builtin(fm, &F::NatCtorIdx, args)
}

/// `foldTaskGet args`: `Task.get (Task.pure v)` is `v`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.foldTaskGet", monad = LcnfFolderM, boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn fold_task_get_entry(fm: &mut FolderH<'_>, args: &LArray<Arg>) -> FOpt {
    run_builtin(fm, &F::TaskGet, args)
}

// ----- `natPowThreshold`, `getFolder` and `registerFolder`

/// `natPowThreshold`: `foldNatPow` evaluates `a ^ b` only for `b` below it.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.natPowThreshold",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn nat_pow_threshold_entry() -> Nat {
    Nat::small(256)
}

/// `getFolder declName` (`CoreM`): the folder `declName` defines (`getFolderCore`, its
/// `evalConstCheck`), or its error thrown (`ofExcept`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getFolder",
    boxed
)]
pub fn get_folder_entry(m: &mut lean_types::monad::CoreM<'_>, decl_name: Name) -> Res<Obj> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::init::prelude::{Except, ExceptView};
    let env = m.env().clone();
    let opts = m.options().clone();
    let r = Except::<LString, Obj>::from_obj(
        crate::compiler::lcnf::constant_fold::get_folder_core_unsafe_entry(env, &opts, decl_name),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(a0.clone());
            Err(crate::compiler::lcnf::types::throw_core_error(m, msg))
        }
    }
}

/// `registerFolder declName folderDeclName` (`CoreM`): `folderDeclName`'s folder added to
/// `folderExt` for `declName`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.registerFolder", boxed)]
pub fn register_folder_entry(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    folder_decl_name: Name,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::{
        FolderEntry, FolderEntryApi as _, FolderOleanEntry, FolderOleanEntryApi as _,
    };
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let folder = get_folder_entry(m, folder_decl_name.clone())?;
    let entry = FolderEntry::mk(FolderOleanEntry::mk(decl_name, folder_decl_name), folder);
    let ext = crate::lean_globals::lean::compiler::lcnf::simp::constant_fold::FOLDER_EXT
        .get()
        .clone();
    let async_mode = ext.to_env_extension().async_mode().clone();
    m.modify_env(|env| {
        crate::core::rt::compat::persistent_ext_add_entry(
            ext,
            env,
            entry,
            &async_mode,
            Name::anonymous(),
            lean_types::compat::write_log_missing(),
        )
    });
    Ok(())
}

/// `getFolderCoreUnsafe env opts declName`: `declName`'s value as a `Folder`
/// (`env.evalConstCheck Folder opts ``Folder declName`), or the error.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getFolderCoreUnsafe",
    boxed
)]
pub fn get_folder_core_unsafe_entry(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    decl_name: Name,
) -> Obj {
    crate::env::environment::eval_const_check(
        env,
        opts,
        name(&["Lean", "Compiler", "LCNF", "Simp", "ConstantFold", "Folder"]),
        decl_name,
    )
}

// ----- the `Literal` instances: closures of the compiled literal helpers (now these ports'
// entries), as the compiled constants build them

lean_obj::import! {
    pap fn get_nat_lit_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_getNatLit___boxed" / 6;
    pap fn mk_nat_lit_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_mkNatLit___boxed" / 7;
    pap fn get_string_lit_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_getStringLit___boxed" / 6;
    pap fn mk_string_lit_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_mkStringLit___boxed" / 7;
    pap fn get_bool_lit_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_getBoolLit___boxed" / 6;
    pap fn mk_bool_lit_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_mkBoolLit___boxed" / 7;
    pap fn uint8_match_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt8___lam__0___boxed" / 1;
    pap fn uint8_ctor_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt8___lam__1___boxed" / 1;
    pap fn uint16_match_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt16___lam__0___boxed" / 1;
    pap fn uint16_ctor_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt16___lam__1___boxed" / 1;
    pap fn uint32_match_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt32___lam__0___boxed" / 1;
    pap fn uint32_ctor_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt32___lam__1___boxed" / 1;
    pap fn uint64_match_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt64___lam__0___boxed" / 1;
    pap fn uint64_ctor_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_instLiteralUInt64___lam__1___boxed" / 1;
}

fn literal_of(get: lean_obj::closure::Closure, mk: lean_obj::closure::Closure) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::{Literal, LiteralApi as _};
    Literal::<Obj>::mk(get.into_obj(), mk.into_obj()).into_obj()
}

/// `getCharLit`/`mkCharLit` arrived in v4.36 (spec 036 FR4).
fn char_literal_instance() -> Obj {
    {
        lean_obj::import! {
            pap fn get_char_lit_pap() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Simp_ConstantFold_getCharLit___boxed" / 6;
            pap fn mk_char_lit_pap() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Simp_ConstantFold_mkCharLit___boxed" / 7;
        }
        literal_of(get_char_lit_pap(), mk_char_lit_pap())
    }
}

/// The instances, built once (spec 002 FR16): Nat, String, Bool, Char, UInt8, UInt16, UInt32, UInt64.
static LITERAL_INSTANCES: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_obj::Value as _;
    LArray::from_vec(vec![
        literal_of(get_nat_lit_pap(), mk_nat_lit_pap()),
        literal_of(get_string_lit_pap(), mk_string_lit_pap()),
        literal_of(get_bool_lit_pap(), mk_bool_lit_pap()),
        char_literal_instance(),
        mk_uint_instance(uint8_match_pap().into_obj(), uint8_ctor_pap().into_obj()),
        mk_uint_instance(uint16_match_pap().into_obj(), uint16_ctor_pap().into_obj()),
        mk_uint_instance(uint32_match_pap().into_obj(), uint32_ctor_pap().into_obj()),
        mk_uint_instance(uint64_match_pap().into_obj(), uint64_ctor_pap().into_obj()),
    ])
    .into_obj()
});

fn literal_instance(i: usize) -> Obj {
    LArray::<Obj>::cast_ref(LITERAL_INSTANCES.get())
        .get(i)
        .cloned()
        .expect("eight instances")
}

/// `instLiteralNat`: `⟨getNatLit, mkNatLit⟩`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralNat",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_nat() -> Obj {
    literal_instance(0)
}
/// `instLiteralString`: `⟨getStringLit, mkStringLit⟩`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralString",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_string() -> Obj {
    literal_instance(1)
}
/// `instLiteralBool`: `⟨getBoolLit, mkBoolLit⟩`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralBool",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_bool() -> Obj {
    literal_instance(2)
}
/// `instLiteralChar`: `⟨getCharLit, mkCharLit⟩`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralChar",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_char() -> Obj {
    literal_instance(3)
}
/// `instLiteralUInt8`: `mkUIntInstance (fun | .uint8 x => some x | _ => none) .uint8`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt8",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_uint8() -> Obj {
    literal_instance(4)
}
/// `instLiteralUInt16`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt16",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_uint16() -> Obj {
    literal_instance(5)
}
/// `instLiteralUInt32`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt32",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_uint32() -> Obj {
    literal_instance(6)
}
/// `instLiteralUInt64`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt64",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn inst_literal_uint64() -> Obj {
    literal_instance(7)
}

/// `instLiteralUInt8._lam_0 v`: `some x` for `.uint8 x`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt8._lam_0", boxed)]
pub fn inst_literal_uint8_lam_0(v: &Obj) -> Obj {
    use lean_obj::Value as _;
    let r = match LitValue::cast_ref(v).view() {
        LitValueView::Uint8 { val } => lean_types::Option::some(lean_types::Boxed::new(val)),
        _ => lean_types::Option::none(),
    };
    r.into_obj()
}
/// `instLiteralUInt8._lam_1 x`: `.uint8 x`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt8._lam_1", boxed)]
pub fn inst_literal_uint8_lam_1(x: u8) -> Obj {
    lean_obj::Value::into_obj(LitValue::uint8(x))
}
/// `instLiteralUInt16._lam_0 v`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt16._lam_0", boxed)]
pub fn inst_literal_uint16_lam_0(v: &Obj) -> Obj {
    use lean_obj::Value as _;
    let r = match LitValue::cast_ref(v).view() {
        LitValueView::Uint16 { val } => lean_types::Option::some(lean_types::Boxed::new(val)),
        _ => lean_types::Option::none(),
    };
    r.into_obj()
}
/// `instLiteralUInt16._lam_1 x`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt16._lam_1", boxed)]
pub fn inst_literal_uint16_lam_1(x: u16) -> Obj {
    lean_obj::Value::into_obj(LitValue::uint16(x))
}
/// `instLiteralUInt32._lam_0 v`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt32._lam_0", boxed)]
pub fn inst_literal_uint32_lam_0(v: &Obj) -> Obj {
    use lean_obj::Value as _;
    let r = match LitValue::cast_ref(v).view() {
        LitValueView::Uint32 { val } => lean_types::Option::some(lean_types::Boxed::new(val)),
        _ => lean_types::Option::none(),
    };
    r.into_obj()
}
/// `instLiteralUInt32._lam_1 x`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt32._lam_1", boxed)]
pub fn inst_literal_uint32_lam_1(x: u32) -> Obj {
    lean_obj::Value::into_obj(LitValue::uint32(x))
}
/// `instLiteralUInt64._lam_0 v`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt64._lam_0", boxed)]
pub fn inst_literal_uint64_lam_0(v: &Obj) -> Obj {
    use lean_obj::Value as _;
    let r = match LitValue::cast_ref(v).view() {
        LitValueView::Uint64 { val } => lean_types::Option::some(lean_types::Boxed::new(val)),
        _ => lean_types::Option::none(),
    };
    r.into_obj()
}
/// `instLiteralUInt64._lam_1 x`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.instLiteralUInt64._lam_1", boxed)]
pub fn inst_literal_uint64_lam_1(x: u64) -> Obj {
    lean_obj::Value::into_obj(LitValue::uint64(x))
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_153._boxed_const_1", module = "Lean.Compiler.LCNF.Simp.ConstantFold")] pub c_l_lean_compiler_lcnf_simp_constantfold_arithmeticfolders_closed_153_boxed_const_1 "Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_153._boxed_const_1" = {
        let x_1 = 1u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_157._boxed_const_1", module = "Lean.Compiler.LCNF.Simp.ConstantFold")] pub c_l_lean_compiler_lcnf_simp_constantfold_arithmeticfolders_closed_157_boxed_const_1 "Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_157._boxed_const_1" = {
        let x_1 = 4294967295u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_97._boxed_const_1", module = "Lean.Compiler.LCNF.Simp.ConstantFold")] pub c_l_lean_compiler_lcnf_simp_constantfold_arithmeticfolders_closed_97_boxed_const_1 "Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_97._boxed_const_1" = {
        let x_1 = 0u32;
        boxed(x_1 as usize)
    } }
}
