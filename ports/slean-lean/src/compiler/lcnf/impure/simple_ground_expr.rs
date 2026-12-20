//! Port of `Lean.Compiler.LCNF.SimpleGroundExpr` (`src/Lean/Compiler/LCNF/SimpleGroundExpr.lean`):
//! declarations whose value is a statically initializable object (string, constructor, closure,
//! name and array literals), recorded for `EmitC`. The extension's registration and the pass
//! structure stay Lean's; the detection's state is Rust data (spec 023 FR71).

use crate::compiler::lcnf::impure::lcnf_m::{CompilerTrace, expr_is_possible_ref};
use crate::compiler::to_ir_type::{ImpureType, impure_type, name1};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeView, CtorInfo, Decl, DeclValueView, LetDecl, LetValue, LetValueView,
    LitValueView,
};
use lean_types::lean::compiler::lcnf::simple_ground_expr::{
    SimpleGroundArg, SimpleGroundArgApi, SimpleGroundArgView, SimpleGroundExpr,
    SimpleGroundExprApi, SimpleGroundExprView, SimpleGroundExtState, SimpleGroundExtStateApi,
};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{EnvExtension, EnvExtensionApi, LeanEnvironment};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_rt::containers::PersistentHashMapExt;
use std::collections::HashMap;
use std::rc::Rc;

/// A Lean-style list, shared by the builders that extend it.
struct GNode(GArg, GList);
type GList = Option<Rc<GNode>>;

/// A builder's elements in array order (`(elem :: elems).toArray.reverse`).
fn in_order(l: &GList) -> Vec<GArg> {
    let mut v = Vec::new();
    let mut l = l;
    while let Some(node) = l {
        v.push(node.0.clone());
        l = &node.1;
    }
    v.reverse();
    v
}

fn ext() -> &'static EnvExtension<Obj> {
    EnvExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::lcnf::simple_ground_expr::SIMPLE_GROUND_DECL_EXT
            .get()
            .as_obj(),
    )
}

/// `simpleGroundDeclExt.getState env`.
fn state(env: &LeanEnvironment) -> SimpleGroundExtState {
    let e = ext();
    let s = crate::env::environment::get_state_unsafe(
        &lean_types::init::prelude::Inhabited::cast_ref(
            crate::lean_globals::lean::compiler::lcnf::simple_ground_expr::INST_INHABITED_SIMPLE_GROUND_EXT_STATE.get().as_obj(),
        )
        .clone(),
        e,
        env.clone(),
        &e.async_mode().clone(),
        Name::anonymous(),
        false,
    );
    SimpleGroundExtState::from_obj(s)
}

/// `simpleGroundDeclExt.getState env` for a lookup of `decl_name` only: spec 031 FR99, recorded as
/// a read of that key (the state is a map by name).
fn state_at(env: &LeanEnvironment, decl_name: &Name) -> SimpleGroundExtState {
    if slean_record::active() {
        slean_record::keyed::read(
            slean_record::keyed::ext_fp(
                &lean_types::lean::environment::EnvExtensionApi::name(ext()).clone(),
            ),
            decl_name,
        );
    }
    slean_record::unrecorded(|| state(env))
}

fn const_names(s: &SimpleGroundExtState) -> &PersistentHashMap<Name, SimpleGroundExpr> {
    PersistentHashMap::<Name, SimpleGroundExpr>::cast_ref(s.const_names())
}

/// `Lean.Compiler.LCNF.addSimpleGroundDecl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.addSimpleGroundDecl")]
pub fn add_simple_ground_decl(
    env: LeanEnvironment,
    decl_name: Name,
    expr: SimpleGroundExpr,
) -> LeanEnvironment {
    let x = ext();
    let env = if x.log_writes() {
        crate::env::environment::panic_unlogged_write(x.clone(), &env)
    } else {
        env
    };
    let f = add_simple_ground_decl_modify(decl_name.into_obj(), expr.into_obj());
    crate::env::environment::modify_state_core(
        x.clone(),
        env,
        f.into_obj(),
        &x.async_mode().clone(),
        Name::anonymous(),
        true,
    )
}

/// `Lean.Compiler.LCNF.getSimpleGroundExpr` on a borrowed environment.
pub fn get_simple_ground_expr_ref(
    env: &LeanEnvironment,
    decl_name: &Name,
) -> Option<SimpleGroundExpr> {
    const_names(&state_at(env, decl_name))
        .find(decl_name)
        .cloned()
}

/// `Lean.Compiler.LCNF.getSimpleGroundExpr`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getSimpleGroundExpr", boxed)]
pub fn get_simple_ground_expr(env: LeanEnvironment, decl_name: &Name) -> LOption<SimpleGroundExpr> {
    LOption::from_option(get_simple_ground_expr_ref(&env, decl_name))
}

/// `Lean.Compiler.LCNF.getSimpleGroundExprWithResolvedRefs` on a borrowed environment: through
/// `reference`s to an actual value.
pub fn get_simple_ground_expr_with_resolved_refs_ref(
    env: &LeanEnvironment,
    decl_name: &Name,
) -> Option<SimpleGroundExpr> {
    let mut decl_name = decl_name.clone();
    loop {
        let val = get_simple_ground_expr_ref(env, &decl_name);
        match val.as_ref().map(|v| v.view()) {
            Some(SimpleGroundExprView::Reference { n }) => decl_name = n.clone(),
            _ => return val,
        }
    }
}

/// `Lean.Compiler.LCNF.getSimpleGroundExprWithResolvedRefs`.
pub fn get_simple_ground_expr_with_resolved_refs(
    env: LeanEnvironment,
    decl_name: &Name,
) -> LOption<SimpleGroundExpr> {
    LOption::from_option(get_simple_ground_expr_with_resolved_refs_ref(
        &env, decl_name,
    ))
}

/// `Lean.Compiler.LCNF.isSimpleGroundDecl` on a borrowed environment.
pub fn is_simple_ground_decl_ref(env: &LeanEnvironment, decl_name: &Name) -> bool {
    const_names(&state_at(env, decl_name)).contains(decl_name)
}

/// `Lean.Compiler.LCNF.isSimpleGroundDecl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.isSimpleGroundDecl", boxed)]
pub fn is_simple_ground_decl(env: LeanEnvironment, decl_name: &Name) -> bool {
    is_simple_ground_decl_ref(&env, decl_name)
}

/// `Lean.Compiler.LCNF.uint64ToByteArrayLE`.
pub fn uint64_to_byte_array_le_rs(n: u64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

/// `Lean.Compiler.LCNF.uint64ToByteArrayLE`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.uint64ToByteArrayLE", boxed)]
pub fn uint64_to_byte_array_le(n: u64) -> LArray<Boxed<u8>> {
    bytes_array(&uint64_to_byte_array_le_rs(n))
}

fn bytes_array(v: &[u8]) -> LArray<Boxed<u8>> {
    LArray::from_vec(v.iter().map(|b| Boxed::new(*b)).collect())
}

fn u64_array(v: &[u64]) -> LArray<Boxed<u64>> {
    LArray::from_vec(v.iter().map(|b| Boxed::new(*b)).collect())
}

/// `Lean.Compiler.LCNF.SimpleGroundArg`, Rust side.
#[derive(Clone)]
enum GArg {
    Tagged(Nat),
    Reference(Name),
}

impl GArg {
    fn to_lean(&self) -> SimpleGroundArg {
        match self {
            GArg::Tagged(v) => SimpleGroundArg::tagged(v.clone()),
            GArg::Reference(n) => SimpleGroundArg::reference(n.clone()),
        }
    }
}

fn gargs(v: &[GArg]) -> LArray<SimpleGroundArg> {
    LArray::from_vec(v.iter().map(GArg::to_lean).collect())
}

/// `Lean.Compiler.LCNF.SimpleGroundValue` (private).
#[derive(Clone)]
enum GValue {
    Arg(GArg),
    Uint8(u8),
    Uint16(u16),
    Uint32(u32),
    Uint64(u64),
    Usize(u64),
    /// The elements in reverse order (a shared list, as Lean's), and the remaining capacity.
    ArrayBuilder(GList, Nat),
}

/// `compileToSimpleGroundExpr`'s `DetectState` and environment.
struct Detect<'e> {
    env: &'e LeanEnvironment,
    ground_map: HashMap<FVarId, GValue>,
}

type D<T> = Option<T>;

fn guard(b: bool) -> D<()> {
    if b { Some(()) } else { None }
}

/// `n == ``Foo.bar` for a name given by its components.
fn name_is(n: &Name, comps: &[&str]) -> bool {
    let mut n = n;
    for c in comps.iter().rev() {
        match n.view() {
            NameView::Str { pre, str } if str.as_str() == *c => n = pre,
            _ => return false,
        }
    }
    matches!(n.view(), NameView::Anonymous)
}

impl Detect<'_> {
    /// `groundMap[fvarId]!`.
    fn get(&self, fvar_id: &FVarId) -> GValue {
        match self.ground_map.get(fvar_id) {
            Some(v) => v.clone(),
            None => crate::compiler_ir::hash_map_get_bang_missing(GValue::Arg(GArg::Tagged(
                Nat::small(0),
            ))),
        }
    }

    /// `record`.
    fn record(&mut self, id: &FVarId, val: GValue) {
        self.ground_map.insert(id.clone(), val);
    }

    /// `compileToSimpleGroundExpr.go`.
    fn go(&mut self, code: &Code) -> D<SimpleGroundExpr> {
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Let { decl, k } => {
                    let ret = match k.view() {
                        CodeView::Return { fvar_id } => Some(fvar_id),
                        CodeView::Inc {
                            persistent: true,
                            k: k2,
                            ..
                        } => match k2.view() {
                            CodeView::Return { fvar_id } => Some(fvar_id),
                            _ => None,
                        },
                        _ => None,
                    };
                    match ret {
                        Some(fvar_id) => {
                            guard(decl.fvar_id() == fvar_id)?;
                            return self.compile_final_let(decl.value());
                        }
                        None => return self.compile_non_final_let(decl, k),
                    }
                }
                CodeView::Inc {
                    persistent: true,
                    k,
                    ..
                } => code = k,
                _ => return None,
            }
        }
    }

    /// `compileToSimpleGroundExpr.compileNonFinalLet`.
    fn compile_non_final_let(&mut self, decl: &LetDecl, k: &Code) -> D<SimpleGroundExpr> {
        let fvar_id = decl.fvar_id();
        match decl.value().view() {
            LetValueView::Fap { r#fn, args } if args.is_empty() => {
                guard(is_simple_ground_decl_ref(self.env, r#fn))?;
                self.record(fvar_id, GValue::Arg(GArg::Reference(r#fn.clone())));
                self.go(k)
            }
            LetValueView::Lit { value } => {
                match value.view() {
                    LitValueView::Nat { val } => match impure_type(decl.r#type()) {
                        Some(ImpureType::Tagged) => {
                            guard(*val < Nat::from_u64(1 << 31))?;
                            self.record(fvar_id, GValue::Arg(GArg::Tagged(val.clone())));
                        }
                        _ => return None,
                    },
                    LitValueView::Uint8 { val } => self.record(fvar_id, GValue::Uint8(val)),
                    LitValueView::Uint16 { val } => self.record(fvar_id, GValue::Uint16(val)),
                    LitValueView::Uint32 { val } => self.record(fvar_id, GValue::Uint32(val)),
                    LitValueView::Uint64 { val } => self.record(fvar_id, GValue::Uint64(val)),
                    LitValueView::Usize { val } => self.record(fvar_id, GValue::Usize(val)),
                    LitValueView::Str { .. } | LitValueView::ByteArray { .. } => return None,
                    LitValueView::_Phantom(..) => unreachable!(),
                }
                self.go(k)
            }
            LetValueView::Ctor { i, args } => {
                let iv = i.view();
                if ctor_info_is_scalar(i) {
                    self.record(fvar_id, GValue::Arg(GArg::Tagged(iv.cidx.clone())));
                    self.go(k)
                } else {
                    let obj_args = self.compile_args(args)?;
                    let usize_args = vec![0u64; iv.usize.to_u64()? as usize];
                    // Align to 8 bytes for alignment with `lean_object*`.
                    let align = |v: u64, a: u64| (v / a) * a + a * u64::from(v % a != 0);
                    let aligned_ssize = align(iv.ssize.to_u64()?, 8);
                    let ssize_args = vec![0u8; aligned_ssize as usize];
                    self.compile_set_chain(fvar_id, i, obj_args, usize_args, ssize_args, k)
                }
            }
            LetValueView::Box { fvar_id: x, .. } => match self.get(x) {
                GValue::Uint8(v) => {
                    self.record(fvar_id, GValue::Arg(GArg::Tagged(Nat::from_u64(v as u64))));
                    self.go(k)
                }
                GValue::Uint16(v) => {
                    self.record(fvar_id, GValue::Arg(GArg::Tagged(Nat::from_u64(v as u64))));
                    self.go(k)
                }
                // Boxed uint32/uint64 get extracted into separate closed terms automatically.
                _ => None,
            },
            LetValueView::Fap { r#fn, args }
                if (name_is(r#fn, &["Array", "mkEmpty"])
                    || name_is(r#fn, &["Array", "emptyWithCapacity"]))
                    && args.len() == 2 =>
            {
                let (ArgView::Erased, ArgView::Fvar { fvar_id: size_id }) =
                    (args.get(0)?.view(), args.get(1)?.view())
                else {
                    return None;
                };
                let GValue::Arg(GArg::Tagged(size)) = self.get(size_id) else {
                    return None;
                };
                self.record(fvar_id, GValue::ArrayBuilder(None, size));
                self.go(k)
            }
            LetValueView::Fap { r#fn, args }
                if name_is(r#fn, &["Array", "push"]) && args.len() == 3 =>
            {
                let (
                    ArgView::Erased,
                    ArgView::Fvar { fvar_id: arr_id },
                    ArgView::Fvar { fvar_id: elem_id },
                ) = (
                    args.get(0)?.view(),
                    args.get(1)?.view(),
                    args.get(2)?.view(),
                )
                else {
                    return None;
                };
                let GValue::ArrayBuilder(elems, remaining) = self.get(arr_id) else {
                    return None;
                };
                let GValue::Arg(elem_arg) = self.get(elem_id) else {
                    return None;
                };
                let elems = Some(Rc::new(GNode(elem_arg, elems)));
                self.record(
                    fvar_id,
                    GValue::ArrayBuilder(elems, remaining.sub(&Nat::small(1))),
                );
                self.go(k)
            }
            _ => None,
        }
    }

    /// `compileToSimpleGroundExpr.compileSetChain`.
    fn compile_set_chain(
        &mut self,
        id: &FVarId,
        info: &CtorInfo,
        obj_args: Vec<GArg>,
        mut usize_args: Vec<u64>,
        mut scalar_args: Vec<u8>,
        code: &Code,
    ) -> D<SimpleGroundExpr> {
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Return { fvar_id } => {
                    guard(id == fvar_id)?;
                    return Some(SimpleGroundExpr::ctor(
                        info.view().cidx.clone(),
                        gargs(&obj_args),
                        u64_array(&usize_args),
                        bytes_array(&scalar_args),
                    ));
                }
                CodeView::Sset {
                    fvar_id: id2,
                    i,
                    offset,
                    y,
                    k,
                    ..
                } => {
                    guard(id == id2)?;
                    let i = i
                        .sub(&Nat::from_u64(obj_args.len() as u64))
                        .sub(&Nat::from_u64(usize_args.len() as u64));
                    let offset = i.mul(&Nat::small(8)).add(offset);
                    let offset = offset.to_u64().map_or(usize::MAX, |o| o as usize);
                    let mut set = |at: usize, b: u8| {
                        // `Array.set!`: out of bounds leaves the array unchanged.
                        if let Some(slot) = scalar_args.get_mut(at) {
                            *slot = b;
                        } else {
                            crate::compiler_ir::array_set_bang_out_of_bounds();
                        }
                    };
                    let bytes: Vec<u8> = match self.get(y) {
                        GValue::Uint8(v) => vec![v],
                        GValue::Uint16(v) => v.to_le_bytes().to_vec(),
                        GValue::Uint32(v) => v.to_le_bytes().to_vec(),
                        GValue::Uint64(v) => v.to_le_bytes().to_vec(),
                        _ => return None,
                    };
                    for (j, b) in bytes.into_iter().enumerate() {
                        set(offset.saturating_add(j), b);
                    }
                    code = k;
                }
                CodeView::Uset {
                    fvar_id: id2,
                    i,
                    y,
                    k,
                } => {
                    guard(id == id2)?;
                    let i = i.sub(&Nat::from_u64(obj_args.len() as u64));
                    let GValue::Usize(v) = self.get(y) else {
                        return None;
                    };
                    match i.to_u64().and_then(|i| usize_args.get_mut(i as usize)) {
                        Some(slot) => *slot = v,
                        None => crate::compiler_ir::array_set_bang_out_of_bounds(),
                    }
                    code = k;
                }
                _ => return None,
            }
        }
    }

    /// `compileToSimpleGroundExpr.compileFinalLet`.
    fn compile_final_let(&mut self, e: &LetValue) -> D<SimpleGroundExpr> {
        match e.view() {
            LetValueView::Lit { value } => match value.view() {
                LitValueView::Str { val } => Some(SimpleGroundExpr::string(val.clone())),
                LitValueView::ByteArray { val } => {
                    let bs = lean_obj::LByteArray::cast_ref(val.as_obj()).as_slice();
                    let arr = LArray::from_iter(bs.iter().map(|&b| lean_types::Boxed::new(b)));
                    Some(SimpleGroundExpr::byte_array(arr))
                }
                _ => None,
            },
            LetValueView::Ctor { i, args } => {
                let iv = i.view();
                guard(iv.usize.is_zero() && iv.ssize.is_zero() && !args.is_empty())?;
                let objs = self.compile_args(args)?;
                Some(SimpleGroundExpr::ctor(
                    iv.cidx.clone(),
                    gargs(&objs),
                    LArray::new(),
                    LArray::new(),
                ))
            }
            LetValueView::Fap { r#fn, args }
                if name_is(r#fn, &["Lean", "Name", "num", "_override"]) =>
            {
                let pre = self.compile_arg(&array_get_bang(args, 0))?;
                let GArg::Tagged(i) = self.compile_arg(&array_get_bang(args, 1))? else {
                    return None;
                };
                let name = Name::num(self.interp_name_literal(&pre)?, i.clone());
                let hash = name.hash();
                Some(SimpleGroundExpr::ctor(
                    Nat::small(2),
                    gargs(&[pre, GArg::Tagged(i)]),
                    LArray::new(),
                    uint64_to_byte_array_le(hash),
                ))
            }
            LetValueView::Fap { r#fn, args }
                if name_is(r#fn, &["Lean", "Name", "str", "_override"]) =>
            {
                let pre = self.compile_arg(&array_get_bang(args, 0))?;
                let (r, s) = self.compile_str_arg(&array_get_bang(args, 1))?;
                let name = Name::str(self.interp_name_literal(&pre)?, s);
                let hash = name.hash();
                Some(SimpleGroundExpr::ctor(
                    Nat::small(1),
                    gargs(&[pre, GArg::Reference(r)]),
                    LArray::new(),
                    uint64_to_byte_array_le(hash),
                ))
            }
            LetValueView::Fap { r#fn, args } if is_name_mk_str(r#fn) => {
                let mut name_acc = Name::anonymous();
                let mut processed = Vec::with_capacity(args.len());
                for arg in args.iter() {
                    let (r, s) = self.compile_str_arg(arg)?;
                    name_acc = Name::str(name_acc, s);
                    processed.push(Prod::new(r, Boxed::new(name_acc.hash())));
                }
                Some(SimpleGroundExpr::name_mk_str(LArray::from_vec(processed)))
            }
            LetValueView::Fap { r#fn, args }
                if (name_is(r#fn, &["Array", "mkEmpty"])
                    || name_is(r#fn, &["Array", "emptyWithCapacity"]))
                    && args.len() == 2 =>
            {
                let (ArgView::Erased, ArgView::Fvar { fvar_id: size_id }) =
                    (args.get(0)?.view(), args.get(1)?.view())
                else {
                    return self.compile_final_let_rest(e);
                };
                let GValue::Arg(GArg::Tagged(size)) = self.get(size_id) else {
                    return None;
                };
                guard(size.is_zero())?;
                Some(SimpleGroundExpr::array(LArray::new()))
            }
            LetValueView::Fap { r#fn, args }
                if name_is(r#fn, &["ByteArray", "mk"]) && args.len() == 1 =>
            {
                let ArgView::Fvar { fvar_id: arg_id } = args.get(0)?.view() else {
                    return self.compile_final_let_rest(e);
                };
                match self.get(arg_id) {
                    GValue::ArrayBuilder(elems, remaining) if remaining.is_zero() => {
                        Some(SimpleGroundExpr::byte_array(bytes_array(&bytes_in_order(
                            &in_order(&elems),
                        )?)))
                    }
                    GValue::Arg(GArg::Reference(r)) => {
                        let Some(g) = get_simple_ground_expr_with_resolved_refs_ref(self.env, &r)
                        else {
                            return None;
                        };
                        let SimpleGroundExprView::Array { elems } = g.view() else {
                            return None;
                        };
                        let mut bytes = Vec::with_capacity(elems.len());
                        for elem in elems.iter() {
                            let SimpleGroundArgView::Tagged { val } = elem.view() else {
                                return None;
                            };
                            bytes.push(nat_to_u8(val));
                        }
                        Some(SimpleGroundExpr::byte_array(bytes_array(&bytes)))
                    }
                    _ => None,
                }
            }
            LetValueView::Fap { r#fn, args }
                if name_is(r#fn, &["Array", "push"]) && args.len() == 3 =>
            {
                let (
                    ArgView::Erased,
                    ArgView::Fvar { fvar_id: arr_id },
                    ArgView::Fvar { fvar_id: elem_id },
                ) = (
                    args.get(0)?.view(),
                    args.get(1)?.view(),
                    args.get(2)?.view(),
                )
                else {
                    return self.compile_final_let_rest(e);
                };
                let GValue::ArrayBuilder(elems, remaining) = self.get(arr_id) else {
                    return None;
                };
                if remaining > Nat::small(1) {
                    return None;
                }
                let GValue::Arg(elem_arg) = self.get(elem_id) else {
                    return None;
                };
                let elems = Some(Rc::new(GNode(elem_arg, elems)));
                Some(SimpleGroundExpr::array(gargs(&in_order(&elems))))
            }
            _ => self.compile_final_let_rest(e),
        }
    }

    /// The cases of `compileFinalLet` after its `Name` and array patterns.
    fn compile_final_let_rest(&mut self, e: &LetValue) -> D<SimpleGroundExpr> {
        match e.view() {
            LetValueView::Fap { r#fn, args } if args.is_empty() => {
                guard(is_simple_ground_decl_ref(self.env, r#fn))?;
                Some(SimpleGroundExpr::reference(r#fn.clone()))
            }
            LetValueView::Box { fvar_id, .. } => match self.get(fvar_id) {
                // TODO (Lean's): boxed uint32 with 32/64-bit restrictions.
                GValue::Uint32(_) => None,
                GValue::Uint64(v) => Some(SimpleGroundExpr::ctor(
                    Nat::small(0),
                    LArray::new(),
                    LArray::new(),
                    uint64_to_byte_array_le(v),
                )),
                GValue::Usize(v) => Some(SimpleGroundExpr::ctor(
                    Nat::small(0),
                    LArray::new(),
                    u64_array(&[v]),
                    LArray::new(),
                )),
                _ => None,
            },
            LetValueView::Pap { r#fn, args } => {
                let ys = self.compile_args(args)?;
                Some(SimpleGroundExpr::pap(r#fn.clone(), gargs(&ys)))
            }
            _ => None,
        }
    }

    /// `compileToSimpleGroundExpr.compileArg`.
    fn compile_arg(&self, arg: &Arg) -> D<GArg> {
        match arg.view() {
            ArgView::Fvar { fvar_id } => match self.get(fvar_id) {
                GValue::Arg(a) => Some(a),
                _ => None,
            },
            ArgView::Erased => Some(GArg::Tagged(Nat::small(0))),
            // Types do not occur in impure code.
            _ => None,
        }
    }

    /// `compileToSimpleGroundExpr.compileArgs`.
    fn compile_args(&self, args: &LArray<Arg>) -> D<Vec<GArg>> {
        args.iter().map(|a| self.compile_arg(a)).collect()
    }

    /// `compileToSimpleGroundExpr.compileStrArg`.
    fn compile_str_arg(&self, arg: &Arg) -> D<(Name, LString)> {
        let ArgView::Fvar { fvar_id } = arg.view() else {
            return None;
        };
        let GValue::Arg(GArg::Reference(r)) = self.get(fvar_id) else {
            return None;
        };
        let g = get_simple_ground_expr_with_resolved_refs_ref(self.env, &r)?;
        let SimpleGroundExprView::String { data } = g.view() else {
            return None;
        };
        Some((r.clone(), data.clone()))
    }

    /// `compileToSimpleGroundExpr.interpStringLiteral`.
    fn interp_string_literal(&self, r: &Name) -> D<LString> {
        let g = get_simple_ground_expr_with_resolved_refs_ref(self.env, r)?;
        match g.view() {
            SimpleGroundExprView::String { data } => Some(data.clone()),
            _ => None,
        }
    }

    /// `compileToSimpleGroundExpr.interpNameLiteral`.
    fn interp_name_literal(&self, arg: &GArg) -> D<Name> {
        match arg {
            GArg::Tagged(v) if v.is_zero() => Some(Name::anonymous()),
            GArg::Reference(r) => {
                let g = get_simple_ground_expr_with_resolved_refs_ref(self.env, r)?;
                match g.view() {
                    SimpleGroundExprView::Ctor { cidx, obj_args, .. }
                        if *cidx == Nat::small(1) && obj_args.len() == 2 =>
                    {
                        let SimpleGroundArgView::Reference { n: r2 } = obj_args.get(1)?.view()
                        else {
                            return None;
                        };
                        let pre = self.interp_name_literal(&garg_of(obj_args.get(0)?)?)?;
                        let s = self.interp_string_literal(r2)?;
                        Some(Name::str(pre, s))
                    }
                    SimpleGroundExprView::Ctor { cidx, obj_args, .. }
                        if *cidx == Nat::small(2) && obj_args.len() == 2 =>
                    {
                        let SimpleGroundArgView::Tagged { val: i } = obj_args.get(1)?.view() else {
                            return None;
                        };
                        let pre = self.interp_name_literal(&garg_of(obj_args.get(0)?)?)?;
                        Some(Name::num(pre, i.clone()))
                    }
                    SimpleGroundExprView::NameMkStr { args } => {
                        let mut acc = Name::anonymous();
                        for p in args.iter() {
                            let part = self.interp_string_literal(p.fst())?;
                            acc = Name::str(acc, part);
                        }
                        Some(acc)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// A `SimpleGroundArg` read back (a raw reference never occurs in a literal's arguments).
fn garg_of(a: &SimpleGroundArg) -> D<GArg> {
    match a.view() {
        SimpleGroundArgView::Tagged { val } => Some(GArg::Tagged(val.clone())),
        SimpleGroundArgView::Reference { n } => Some(GArg::Reference(n.clone())),
        _ => None,
    }
}

/// An `ArrayBuilder`'s elements as bytes (`(elems.mapM ..).toArray.reverse`: the Rust builder
/// keeps them in array order).
fn bytes_in_order(elems: &[GArg]) -> D<Vec<u8>> {
    elems
        .iter()
        .map(|e| match e {
            GArg::Tagged(v) => Some(nat_to_u8(v)),
            _ => None,
        })
        .collect()
}

/// `Nat.toUInt8` (mod 256).
fn nat_to_u8(v: &Nat) -> u8 {
    match v.to_u64() {
        Some(x) => x as u8,
        None => v.modulo(&Nat::small(256)).to_u64().unwrap_or(0) as u8,
    }
}

/// `args[i]!` (`Arg`'s default, `erased`, out of bounds, with `get!`'s panic).
fn array_get_bang(args: &LArray<Arg>, i: usize) -> Arg {
    match args.get(i) {
        Some(a) => a.clone(),
        None => crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased()),
    }
}

/// `CtorInfo.isScalar` (LCNF): `!isRef`, no fields of any kind.
fn ctor_info_is_scalar(i: &CtorInfo) -> bool {
    let v = i.view();
    !(!v.size.is_zero() || !v.usize.is_zero() || !v.ssize.is_zero())
}

/// `Name.mkStr1` .. `Name.mkStr8`.
fn is_name_mk_str(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(
                str.as_str(),
                "mkStr1"
                    | "mkStr2"
                    | "mkStr3"
                    | "mkStr4"
                    | "mkStr5"
                    | "mkStr6"
                    | "mkStr7"
                    | "mkStr8"
            ) && name_is(pre, &["Lean", "Name"])
        }
        _ => false,
    }
}

/// `compileToSimpleGroundExpr`: `code` as a simple ground expression, if it is one.
pub fn compile_to_simple_ground_expr(
    env: &LeanEnvironment,
    code: &Code,
) -> Option<SimpleGroundExpr> {
    let mut d = Detect {
        env,
        ground_map: HashMap::new(),
    };
    d.go(code)
}

crate::static_name! {
    COMPILER_SIMPLE_GROUND = "Compiler.simpleGround";
}

/// `Lean.Compiler.LCNF.Decl.detectSimpleGround`: records `d`'s simple ground expression, if any.
pub fn decl_detect_simple_ground(m: &mut CompilerM<'_>, d: &Decl) -> Result<Obj, Exception> {
    let dv = d.view();
    let DeclValueView::Code { code } = dv.value.view() else {
        return Ok(Obj::boxed(0));
    };
    let sig = dv.to_signature.view();
    if expr_is_possible_ref(sig.r#type) && sig.params.is_empty() {
        let env = m.inner().env();
        if let Some(ground) = compile_to_simple_ground_expr(&env, code) {
            let name = sig.name.clone();
            crate::core::rt::trace::trace(
                &mut CompilerTrace(m),
                COMPILER_SIMPLE_GROUND.get(),
                || crate::m!("Marked ", name.clone(), " as simple ground expr"),
            )?;
            let name = sig.name.clone();
            m.inner_mut()
                .modify_env(|env| add_simple_ground_decl(env, name, ground));
        }
    }
    Ok(Obj::boxed(0))
}

#[allow(dead_code)]
fn _unused(n: &Name) -> Option<&str> {
    name1(n)
}

/// `Lean.Compiler.LCNF.getSimpleGroundExprWithResolvedRefs` (owned name).
#[lean_obj::lean_export("Lean.Compiler.LCNF.getSimpleGroundExprWithResolvedRefs")]
pub fn get_simple_ground_expr_with_resolved_refs_entry(
    env: LeanEnvironment,
    decl_name: Name,
) -> LOption<SimpleGroundExpr> {
    get_simple_ground_expr_with_resolved_refs(env, &decl_name)
}

/// `Lean.Compiler.LCNF.Decl.detectSimpleGround` (owned declaration).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.Decl.detectSimpleGround",
    boxed,
    types(ret = "()")
)]
pub fn decl_detect_simple_ground_entry(m: &mut CompilerM<'_>, d: Decl) -> Result<Obj, Exception> {
    decl_detect_simple_ground(m, &d)
}

/// `addSimpleGroundDecl`'s `modifyState` function: `fun s => { s with constNames :=
/// s.constNames.insert declName expr, revNames := declName :: s.revNames }`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.addSimpleGroundDecl._lam_0")]
pub fn add_simple_ground_decl_lam_0(decl_name: Obj, expr: Obj, s: Obj) -> Obj {
    let (decl_name, expr) = (Name::from_obj(decl_name), SimpleGroundExpr::from_obj(expr));
    let s = SimpleGroundExtState::from_obj(s);
    let map = const_names(&s).clone().insert(decl_name.clone(), expr);
    let rev = List::cons(decl_name, s.rev_names().clone());
    drop(s);
    SimpleGroundExtState::mk(map.into_obj(), rev).into_obj()
}

lean_obj::import! {
    pap fn add_simple_ground_decl_modify(decl_name: Obj, expr: Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_addSimpleGroundDecl___lam__0" / 3;
}

/// `builtin_initialize registerTraceClass `Compiler.simpleGround (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.SimpleGroundExpr.1728217338._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Compiler.simpleGround", true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "SimpleGroundExpr"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            1728217338,
            2,
        ),
    )
}

/// `builtin_initialize simpleGroundDeclExt : EnvExtension SimpleGroundExtState ←
/// registerEnvExtension (pure {}) (asyncMode := .sync) (replay? := some …)`: its `initFn`, the
/// defaults spelled out (`name := decl_name%`, `trackGen := false`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.SimpleGroundExpr.4094625352._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let empty = SimpleGroundExtState::mk(
        PersistentHashMap::<Name, SimpleGroundExpr>::empty().into_obj(),
        List::nil(),
    );
    crate::env::environment::register_env_extension(
        crate::compiler_ir::shared(simple_ground_decl_ext_mk_initial(empty.into_obj()).into_obj()),
        crate::compiler_ir::shared(LOption::some(simple_ground_decl_ext_replay().into_obj())),
        AsyncMode::sync(),
        crate::compiler_ir::shared(private_name()),
        false,
        false,
    )
    .map(Value::into_obj)
}

/// `simpleGroundDeclExt`'s own name, `decl_name%` of a `private` declaration.
fn private_name() -> Name {
    let n =
        crate::core::rt::names::name(&["_private", "Lean", "Compiler", "LCNF", "SimpleGroundExpr"]);
    let n = Name::num(n, Nat::from_u64(0));
    let n = Name::str(n, LString::new("Lean"));
    let n = Name::str(n, LString::new("Compiler"));
    let n = Name::str(n, LString::new("LCNF"));
    Name::str(n, LString::new("simpleGroundDeclExt"))
}

/// `initFn`'s `pure {}`, the initial state passed in (an `IO` action's result).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.initFn._lam_1._@.Lean.Compiler.LCNF.SimpleGroundExpr.4094625352._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_ext_lam_1(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// `initFn`'s `replay?`: the names `newState` added after `oldState`, with their expressions,
/// added to `s`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.SimpleGroundExpr.4094625352._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_ext_lam_0(old_state: &Obj, new_state: Obj, _new_entries: &Obj, s: Obj) -> Obj {
    let old_state = SimpleGroundExtState::cast_ref(old_state);
    let new_state = SimpleGroundExtState::from_obj(new_state);
    let new_names = List::<Name>::from_obj(
        crate::env::environment::take_new_entries(
            List::from_obj(new_state.rev_names().clone().into_obj()),
            List::cast_ref(old_state.rev_names().as_obj()),
        )
        .into_obj(),
    );
    let new_map = const_names(&new_state);
    let mut s = SimpleGroundExtState::from_obj(s);
    for n in new_names.iter() {
        let g = match new_map.find(n) {
            Some(g) => g.clone(),
            None => crate::compiler_ir::panic_at(
                crate::lean_globals::lean::compiler::lcnf::simple_ground_expr::INST_INHABITED_SIMPLE_GROUND_EXPR_DEFAULT
                    .get()
                    .clone(),
                "Lean.PersistentHashMap.find!",
                "Lean.Data.PersistentHashMap",
                178,
                14,
                "key is not in the map",
            ),
        };
        let map = const_names(&s).clone().insert(n.clone(), g);
        let rev = List::cons(n.clone(), s.rev_names().clone());
        s = SimpleGroundExtState::mk(map.into_obj(), rev);
    }
    s.into_obj()
}

lean_obj::import! {
    pap fn simple_ground_decl_ext_mk_initial(initial: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_SimpleGroundExpr_0__Lean_Compiler_LCNF_initFn___lam__1_00___x40_Lean_Compiler_LCNF_SimpleGroundExpr_4094625352____hygCtx___hyg_2____boxed" / 2;
    pap fn simple_ground_decl_ext_replay() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_SimpleGroundExpr_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_SimpleGroundExpr_4094625352____hygCtx___hyg_2____boxed" / 4;
}

/// `detectSimpleGround`'s `run decls` (`detectSimpleGround._lam_0`, the closed term's fixed `0`
/// the `forM` loop's start): each declaration's `detectSimpleGround`, the declarations unchanged.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.detectSimpleGround._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn detect_simple_ground_lam_0(
    m: &mut CompilerM<'_>,
    start: &Obj,
    decls: Obj,
) -> Result<Obj, Exception> {
    let ds = LArray::<Decl>::cast_ref(&decls);
    let start = Nat::cast_ref(start).to_u64().unwrap_or(u64::MAX) as usize;
    for d in ds.iter().skip(start) {
        decl_detect_simple_ground(m, d)?;
    }
    Ok(decls)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_compiler_lcnf_detectsimpleground_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_detectSimpleGround___lam__0___boxed" / 7;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.detectSimpleGround", module = "Lean.Compiler.LCNF.SimpleGroundExpr")] pub c_l_lean_compiler_lcnf_detectsimpleground "Lean.Compiler.LCNF.detectSimpleGround" = {
        let v26_x_1 = nat(0);
        let v29_x_1 = obj(p_l_lean_compiler_lcnf_detectsimpleground_lam_0_boxed_1(v26_x_1.clone()));
        let v28_x_1 = s("detectSimpleGround");
        let v29_x_2 = f_l_lean_name_mkstr1(v28_x_1.clone());
        let v29_x_3 = 0u8;
        let v29_x_4 = 2u8;
        let v29_x_5 = nat(0);
        ctor(0, [v29_x_5.clone(), v29_x_2.clone(), v29_x_1.clone()], 3).u8(0, v29_x_4).u8(1, v29_x_4).u8(2, v29_x_3).finish()
    } }
}
