//! Port of `Lean.Compiler.LCNF.InferBorrow` (`src/Lean/Compiler/LCNF/InferBorrow.lean`): borrow
//! annotations of an SCC's parameters by dataflow (owned variables propagate). The `ParamMap`
//! crossing from `infer` to `apply` is Lean's (built with its compiled `insert`/`erase`, so its
//! iteration order is Lean's); the analysis' sets are Rust data (spec 023 FR71).

use crate::compiler::lcnf::impure::lcnf_m::{
    CompilerTrace, code_update_alts, code_update_cont, code_update_jp, expr_is_possible_ref,
    expr_is_scalar, fun_decl_update, get_binder_name, map_alts_code, param_update_borrow,
};
use crate::compiler::to_ir_type::name1;
use crate::compiler_ir::compiler::export_attr::is_export;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeView, Decl, DeclApi, DeclValue, DeclValueView, FunDeclApi, LetDecl,
    LetDeclApi, LetValue, LetValueView, Param, ParamApi, SignatureApi,
};
use lean_types::lean::compiler::lcnf::infer_borrow::{Key, KeyApi, KeyView, ParamMap, ParamMapApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap as HashMap, FxHashSet as HashSet};

type Res<T> = Result<T, Exception>;

names! {
    COMPILER_INFER_BORROW = "Compiler.inferBorrow";
}

/// `ParamMap.Key`, Rust side.
#[derive(Clone, PartialEq, Eq, Hash)]
enum RKey {
    Decl(Name),
    Jp(Name, FVarId),
}

impl RKey {
    fn to_lean(&self) -> Key {
        match self {
            RKey::Decl(n) => Key::decl(n.clone()),
            RKey::Jp(n, j) => Key::jp(n.clone(), j.clone()),
        }
    }
    fn of_lean(k: &Key) -> RKey {
        match k.view() {
            KeyView::Decl { name } => RKey::Decl(name.clone()),
            KeyView::Jp { name, jp_id } => RKey::Jp(name.clone(), jp_id.clone()),
            KeyView::_Phantom(..) => unreachable!(),
        }
    }
}

/// The `ParamMap`: Lean's object (kept only when an external caller asks for it or tracing needs
/// its initial fold order) and a Rust index of its entries (spec 023 FR71).
struct PMap {
    lean: Option<ParamMap>,
    index: HashMap<RKey, LArray<Param>>,
    annotated_borrows: HashSet<FVarId>,
}

impl PMap {
    fn insert(&mut self, k: RKey, ps: LArray<Param>) {
        if let Some(lean) = self.lean.take() {
            self.lean = Some(param_map_insert(lean, k.to_lean(), ps.clone()));
        }
        self.index.insert(k, ps);
    }
    fn erase(&mut self, k: &RKey) {
        if let Some(lean) = self.lean.take() {
            self.lean = Some(param_map_erase(lean, k.to_lean()));
        }
        self.index.remove(k);
    }
}

/// `Key`'s derived `BEq` and `Hashable` instances, as `Std.HashMap`'s operations receive them.
fn with_key_ops<T>(f: impl FnOnce(&slean_rt::containers::key::Instances<'_>) -> T) -> T {
    let beq = crate::lean_globals::lean::compiler::lcnf::infer_borrow::INST_B_EQ_KEY
        .get()
        .as_obj()
        .clone();
    let hash = crate::lean_globals::lean::compiler::lcnf::infer_borrow::INST_HASHABLE_KEY
        .get()
        .as_obj()
        .clone();
    f(&slean_rt::containers::key::Instances {
        beq: &beq,
        hash: &hash,
    })
}

/// `ParamMap.insert pm k ps` (private, `@[inline]`): `{ pm with map := pm.map.insert k ps }`. The
/// fields leave the structure first, as Lean's compiled code resets it: a structure nothing else
/// holds then leaves its map unique, and the insert updates it in place. Inserting into the map
/// while the structure still held it copied the whole bucket array per insert, quadratic in an
/// SCC's declarations (a 1,000-entry list literal makes 3,001 after `extractClosed`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.insert"
)]
pub fn param_map_insert(pm: ParamMap, k: Key, ps: LArray<Param>) -> ParamMap {
    let (map, annotated) = (pm.map().as_obj().clone(), pm.annotated_borrows().clone());
    drop(pm);
    let map = with_key_ops(|ops| {
        slean_rt::containers::hash_map::raw::insert(ops, map, k.into_obj(), ps.into_obj(), true)
    });
    ParamMap::mk(lean_obj::Lean::from_obj(map), annotated)
}

/// `ParamMap.erase pm k` (private, `@[inline]`): `{ pm with map := pm.map.erase k }`, in place as
/// [`param_map_insert`] is.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.erase"
)]
pub fn param_map_erase(pm: ParamMap, k: Key) -> ParamMap {
    let (map, annotated) = (pm.map().as_obj().clone(), pm.annotated_borrows().clone());
    drop(pm);
    let map = with_key_ops(|ops| slean_rt::containers::hash_map::raw::erase(ops, map, k.as_obj()));
    ParamMap::mk(lean_obj::Lean::from_obj(map), annotated)
}

/// `mkInitParamMap.initParams`.
fn init_params(ps: &LArray<Param>) -> LArray<Param> {
    LArray::from_vec(
        ps.iter()
            .map(|p| p.clone().with_borrow(expr_is_possible_ref(p.r#type())))
            .collect(),
    )
}

/// `Lean.Compiler.LCNF.mkInitParamMap`.
fn mk_init_param_map(m: &mut CompilerM<'_>, decls: &LArray<Decl>, keep_lean: bool) -> PMap {
    let lean = keep_lean.then(|| {
        let empty: lean_types::lean_std::data::hash_map::basic::HashMap<Key, LArray<Param>> =
            lean_obj::Lean::from_obj(slean_rt::containers::hash_map::raw::empty(8));
        let empty_set: lean_types::lean_std::data::hash_set::basic::HashSet<FVarId> =
            slean_rt::containers::hash_set::HashSetExt::empty();
        ParamMap::mk(empty, empty_set)
    });
    let mut pm = PMap {
        lean,
        index: HashMap::default(),
        annotated_borrows: HashSet::default(),
    };
    for decl in decls.iter() {
        let DeclValueView::Code { code } = decl.value().view() else {
            continue;
        };
        let sig = decl.to_signature();
        let exported = is_export(
            crate::core::rt::core_m::CoreOps::env(m.inner()),
            sig.name().clone(),
        );
        let ps = if exported {
            LArray::from_vec(
                sig.params()
                    .iter()
                    .map(|p| p.clone().with_borrow(false))
                    .collect(),
            )
        } else {
            init_params(sig.params())
        };
        pm.insert(RKey::Decl(sig.name().clone()), ps);
        for p in sig.params().iter() {
            if p.borrow() {
                pm.annotated_borrows.insert(p.fvar_id().clone());
            }
        }
        init_go_code(&mut pm, sig.name(), code);
    }
    pm
}

/// `mkInitParamMap.goCode`.
fn init_go_code(pm: &mut PMap, decl_name: &Name, code: &Code) {
    let mut code = code;
    loop {
        match code.view() {
            CodeView::Jp { decl, k } => {
                pm.insert(
                    RKey::Jp(decl_name.clone(), decl.fvar_id().clone()),
                    init_params(decl.params()),
                );
                for p in decl.params().iter() {
                    if p.borrow() {
                        pm.annotated_borrows.insert(p.fvar_id().clone());
                    }
                }
                init_go_code(pm, decl_name, decl.value());
                code = k;
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    init_go_code(
                        pm,
                        decl_name,
                        crate::compiler::lcnf::impure::emit_util::alt_code(alt),
                    );
                }
                return;
            }
            CodeView::Let { k, .. } | CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => {
                code = k
            }
            CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => return,
            _ => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.mkInitParamMap.goCode",
                    "Lean.Compiler.LCNF.InferBorrow",
                    127,
                    61,
                );
                return;
            }
        }
    }
}

/// `Lean.Compiler.LCNF.OwnReason`, borrowed so hitting an already-owned variable clones nothing.
#[derive(Clone, Copy)]
enum Reason<'a> {
    ResetReuse(&'a FVarId),
    ConstructorResult(&'a FVarId),
    ConstructorArg(&'a FVarId),
    ForwardProjectionProp(&'a FVarId),
    BackwardProjectionProp(&'a FVarId),
    FunctionCallResult(&'a FVarId),
    LiteralResult(&'a FVarId),
    FunctionCallArg(&'a FVarId),
    FvarCall(&'a FVarId),
    PartialApplication(&'a FVarId),
    TailCallPreservation(&'a Name),
    JpArgPropagation(&'a FVarId),
    JpTailCallPreservation(&'a FVarId),
    OwnedAnnotation,
}

/// `LitValue.isPossibleRef` (src/Lean/Compiler/LCNF/Basic.lean): a string, or a `Nat` past
/// `2^31 - 1` (`Nat.isPossibleRef`), which are allocated at run time.
fn lit_value_is_possible_ref(v: &lean_types::lean::compiler::lcnf::basic::LitValue) -> bool {
    use lean_types::lean::compiler::lcnf::basic::LitValueView;
    match v.view() {
        LitValueView::Str { .. } => true,
        LitValueView::Nat { val } => *val > lean_obj::Nat::from_u64((1 << 31) - 1),
        _ => false,
    }
}

/// `PP.run (PP.ppFVar fvarId)`: the binder name, else (`try .. catch _`) the variable's name.
fn pp_fvar(m: &mut CompilerM<'_>, f: &FVarId) -> Res<String> {
    let n = lean_obj::except::try_catch(m, |m| get_binder_name(m, f), |_, _| Ok(f.name().clone()))?;
    Ok(n.to_string())
}

impl Reason<'_> {
    /// `OwnReason.toString`.
    fn to_string(&self, m: &mut CompilerM<'_>) -> Res<String> {
        use Reason::*;
        Ok(match self {
            ResetReuse(f) => format!("used in reset reuse {}", pp_fvar(m, f)?),
            ConstructorResult(f) => format!("result of ctor call {}", pp_fvar(m, f)?),
            ConstructorArg(f) => format!("argument to constructor call {}", pp_fvar(m, f)?),
            ForwardProjectionProp(f) => format!("fwd projection propagation {}", pp_fvar(m, f)?),
            BackwardProjectionProp(f) => format!("bkwd projection propagation {}", pp_fvar(m, f)?),
            FunctionCallResult(f) => format!("result of function call {}", pp_fvar(m, f)?),
            LiteralResult(f) => format!("allocated literal {}", pp_fvar(m, f)?),
            FunctionCallArg(f) => format!("owned function argument {}", pp_fvar(m, f)?),
            FvarCall(f) => format!("argument to closure call {}", pp_fvar(m, f)?),
            PartialApplication(f) => format!("argument to pap {}", pp_fvar(m, f)?),
            TailCallPreservation(n) => format!("tail call preservation of {}", n),
            JpArgPropagation(f) => format!("backward propagation from JP {}", pp_fvar(m, f)?),
            JpTailCallPreservation(f) => format!("JP tail call preservation {}", pp_fvar(m, f)?),
            OwnedAnnotation => "Annotated as owned".to_string(),
        })
    }

    /// `OwnReason.isForced`.
    fn is_forced(&self) -> bool {
        use Reason::*;
        !matches!(
            self,
            ConstructorArg(_)
                | FunctionCallArg(_)
                | FvarCall(_)
                | PartialApplication(_)
                | JpArgPropagation(_)
                | ForwardProjectionProp(_)
                | BackwardProjectionProp(_)
        )
    }
}

fn is_array_fn(n: &Name, f: &str) -> bool {
    matches!(n.view(), NameView::Str { pre, str } if str.as_str() == f && name1(pre) == Some("Array"))
}

/// A variable's number in [`Flat`].
type Var = u32;

/// No variable: an argument that is not one (erased, or a type).
const NO_VAR: Var = u32::MAX;

/// A parameter of one of [`Flat`]'s parameter lists: its variable, its borrow flag (the
/// `ParamMap`'s, cleared as `updateParamMap` clears it), and whether its type is a scalar (what
/// `ownArgsUsingParams` tests) and a possible reference (the owned annotations' test).
#[derive(Clone, Copy)]
struct Slot {
    var: Var,
    borrow: bool,
    scalar: bool,
    possible_ref: bool,
}

/// What `getParamInfo` answers for a key: an entry of the `ParamMap` (its slots change as the
/// fixpoint goes), a declaration outside the SCC (its impure signature, read when first asked:
/// `getParamInfo` reads it each time, and throws at the same step when there is none), or nothing
/// (a join point the map lacks: no parameters).
enum KeyKind {
    Map(RKey),
    Signature(Name),
    Empty,
}

/// A key of [`Flat`]: what it is, its slots (`slots[start..start + len]`, a signature's once read).
struct KeyInfo {
    kind: KeyKind,
    start: u32,
    len: u32,
    resolved: bool,
}

/// `OwnReason`, its subject by number: a variable, or (a tail call's) a declaration of the SCC.
#[derive(Clone, Copy)]
enum FReason {
    ResetReuse(Var),
    ConstructorResult(Var),
    ConstructorArg(Var),
    ForwardProjectionProp(Var),
    BackwardProjectionProp(Var),
    FunctionCallResult(Var),
    LiteralResult(Var),
    FunctionCallArg(Var),
    FvarCall(Var),
    PartialApplication(Var),
    TailCallPreservation(u32),
    JpArgPropagation(Var),
    JpTailCallPreservation(Var),
    OwnedAnnotation,
}

/// A step of `collectCode`, listed in the order it takes them ([`Flat::compile_code`]). An argument
/// list is `args[start..start + len]`. The parameters in scope (`withParams`) are lexical: a
/// step's are known when it is compiled.
#[derive(Clone, Copy)]
enum Op {
    /// `updateParamMap` of a key.
    UpdatePm { key: u32 },
    /// `ownFVar v r`.
    Own { v: Var, r: FReason },
    /// `if owned cond then ownFVar v r`.
    OwnIf { cond: Var, v: Var, r: FReason },
    /// `ownArgsIfParam z args`, its arguments those that are parameters in scope.
    OwnArgsIfParam { z: Var, start: u32, len: u32 },
    /// `ownArg r` of each argument.
    OwnArgs { r: FReason, start: u32, len: u32 },
    /// `let z := f args` (arguments given): `getParamInfo (.decl f)`, `ownFVar z`, then
    /// `ownArgsUsingParams`.
    Fap {
        z: Var,
        key: u32,
        start: u32,
        len: u32,
    },
    /// `preserveTailCall` in the declaration numbered `decl`: `getParamInfo (.decl f)`, then
    /// `ownParamsUsingArgs`.
    TailCall {
        decl: u32,
        key: u32,
        start: u32,
        len: u32,
    },
    /// `jmp jp args`: `getParamInfo (.jp ..)`, `ownArgsUsingParams`, then `ownParamsUsingArgs`.
    Jmp {
        jp: Var,
        key: u32,
        start: u32,
        len: u32,
    },
    /// `args[i]!` past the arguments: `Array.get!`'s panic (malformed code).
    ArgOutOfBounds,
    /// `collectCode`'s `unreachable!` (code that a later pass makes).
    Unreachable,
}

/// A declaration of the SCC with code: its name (a tail call's reason).
struct FDecl {
    name: Name,
}

/// `infer`'s fixpoint over the SCC's code compiled once (spec 023 FR71): each variable numbered,
/// each parameter list a run of slots with its type tests made, and the SCC's `collectDecl`s one
/// list of steps in the order they take them (each declaration's ending with its
/// `updateParamMap`). An iteration then reads and writes vectors where `collectCode` walked the
/// Lean objects again and hashed each variable it met (the owned set, the parameters in scope) and
/// tested parameter types at each argument; and it takes only the steps something they read
/// changed for since they last ran (an owned variable, a parameter no longer borrowed): the others
/// would do what they did, which changes nothing. The steps run in the same order with the same
/// results, so the fixpoint's iterations, results and trace are Lean's.
struct Flat {
    vars: Vec<FVarId>,
    var_ids: HashMap<FVarId, Var>,
    owned: Vec<bool>,
    annotated: Vec<bool>,
    annotated_set: HashSet<FVarId>,
    /// While compiling: the parameters in scope (`withParams`), and those each scope added.
    in_scope: Vec<bool>,
    scope_stack: Vec<Var>,
    keys: Vec<KeyInfo>,
    key_ids: HashMap<RKey, u32>,
    slots: Vec<Slot>,
    args: Vec<Var>,
    ops: Vec<Op>,
    decls: Vec<FDecl>,
    /// The steps that read whether a variable is owned, by variable, and a key's borrow flags, by
    /// key: those to run again once it changes.
    var_readers: Vec<Vec<u32>>,
    key_readers: Vec<Vec<u32>>,
    /// The steps to run at each iteration whatever changed: those with an effect each time (an
    /// `Array.get!` panic, an owning a user annotation blocks under tracing, whose trace says so).
    always: Vec<bool>,
    /// The steps to run, by number (a bit each).
    dirty: Vec<u64>,
    modified: bool,
    tracing: bool,
}

impl Flat {
    /// The SCC `decls` compiled over the initial parameter map `pm`.
    fn compile(decls: &LArray<Decl>, pm: &PMap, tracing: bool) -> Flat {
        let mut f = Flat {
            vars: Vec::new(),
            var_ids: HashMap::default(),
            owned: Vec::new(),
            annotated: Vec::new(),
            annotated_set: pm.annotated_borrows.clone(),
            in_scope: Vec::new(),
            scope_stack: Vec::new(),
            keys: Vec::new(),
            key_ids: HashMap::default(),
            slots: Vec::new(),
            args: Vec::new(),
            ops: Vec::new(),
            decls: Vec::new(),
            var_readers: Vec::new(),
            key_readers: Vec::new(),
            always: Vec::new(),
            dirty: Vec::new(),
            modified: false,
            tracing,
        };
        for (k, ps) in &pm.index {
            f.map_key(k.clone(), ps);
        }
        for d in decls.iter() {
            let DeclValueView::Code { code } = d.value().view() else {
                continue;
            };
            let sig = d.to_signature();
            let mark = f.with_params(sig.params());
            f.decls.push(FDecl {
                name: sig.name().clone(),
            });
            f.compile_code(sig.name(), code);
            f.drop_params(mark);
            let key = f.ref_key(RKey::Decl(sig.name().clone()));
            f.ops.push(Op::UpdatePm { key });
        }
        f.index();
        f
    }

    /// The steps' readers and the steps to run every time, all of them to run first.
    fn index(&mut self) {
        self.var_readers = vec![Vec::new(); self.vars.len()];
        self.key_readers = vec![Vec::new(); self.keys.len()];
        self.always = vec![false; self.ops.len()];
        for i in 0..self.ops.len() {
            let op = i as u32;
            match self.ops[i] {
                Op::UpdatePm { key } => {
                    let k = &self.keys[key as usize];
                    for j in k.start..k.start + k.len {
                        let v = self.slots[j as usize].var;
                        self.var_readers[v as usize].push(op);
                    }
                }
                Op::OwnIf { cond, .. } => self.var_readers[cond as usize].push(op),
                Op::Fap { key, .. } => self.key_readers[key as usize].push(op),
                Op::TailCall {
                    key, start, len, ..
                } => {
                    self.key_readers[key as usize].push(op);
                    self.arg_readers(op, start, len);
                }
                Op::Jmp {
                    key, start, len, ..
                } => {
                    self.key_readers[key as usize].push(op);
                    self.arg_readers(op, start, len);
                }
                Op::ArgOutOfBounds | Op::Unreachable => self.always[i] = true,
                Op::Own { .. } | Op::OwnArgsIfParam { .. } | Op::OwnArgs { .. } => {}
            }
        }
        self.dirty = vec![u64::MAX; self.ops.len().div_ceil(64)];
    }

    /// `op` reads whether each of `args[start..start + len]` is owned.
    fn arg_readers(&mut self, op: u32, start: u32, len: u32) {
        for j in start..start + len {
            let a = self.args[j as usize];
            if a != NO_VAR {
                self.var_readers[a as usize].push(op);
            }
        }
    }

    /// The steps reading `readers` run again.
    fn mark(dirty: &mut [u64], readers: &[u32]) {
        for &op in readers {
            dirty[(op / 64) as usize] |= 1 << (op % 64);
        }
    }

    /// The number of variable `x`, given when first met.
    fn var(&mut self, x: &FVarId) -> Var {
        if let Some(&v) = self.var_ids.get(x) {
            return v;
        }
        let v = self.vars.len() as Var;
        self.vars.push(x.clone());
        self.var_ids.insert(x.clone(), v);
        self.owned.push(false);
        self.annotated.push(self.annotated_set.contains(x));
        self.in_scope.push(false);
        if !self.var_readers.is_empty() {
            // A variable met after compiling (an out-of-bounds parameter's): nothing reads it.
            self.var_readers.push(Vec::new());
        }
        v
    }

    /// Slots for the parameters `ps`, as they are.
    fn push_slots(&mut self, ps: &LArray<Param>) -> (u32, u32) {
        let start = self.slots.len() as u32;
        for p in ps.iter() {
            let var = self.var(p.fvar_id());
            let ty = p.r#type();
            self.slots.push(Slot {
                var,
                borrow: p.borrow(),
                scalar: expr_is_scalar(ty),
                possible_ref: expr_is_possible_ref(ty),
            });
        }
        (start, ps.len() as u32)
    }

    /// The key of the `ParamMap` entry `k := ps`.
    fn map_key(&mut self, k: RKey, ps: &LArray<Param>) {
        let (start, len) = self.push_slots(ps);
        self.key_ids.insert(k.clone(), self.keys.len() as u32);
        self.keys.push(KeyInfo {
            kind: KeyKind::Map(k),
            start,
            len,
            resolved: true,
        });
    }

    /// The key `getParamInfo k` reads: the map's entry, else a declaration's signature, else none.
    fn ref_key(&mut self, k: RKey) -> u32 {
        if let Some(&id) = self.key_ids.get(&k) {
            return id;
        }
        let kind = match &k {
            RKey::Decl(f) => KeyKind::Signature(f.clone()),
            RKey::Jp(..) => KeyKind::Empty,
        };
        let id = self.keys.len() as u32;
        self.keys.push(KeyInfo {
            resolved: matches!(kind, KeyKind::Empty),
            kind,
            start: 0,
            len: 0,
        });
        self.key_ids.insert(k, id);
        id
    }

    /// `withParams ps`'s scope, while compiling: the parameters newly in scope, recorded.
    fn with_params(&mut self, ps: &LArray<Param>) -> usize {
        let mark = self.scope_stack.len();
        for p in ps.iter() {
            let v = self.var(p.fvar_id());
            if !self.in_scope[v as usize] {
                self.in_scope[v as usize] = true;
                self.scope_stack.push(v);
            }
        }
        mark
    }

    /// The end of a [`Flat::with_params`] scope.
    fn drop_params(&mut self, mark: usize) {
        for v in self.scope_stack.drain(mark..) {
            self.in_scope[v as usize] = false;
        }
    }

    /// The arguments `args`, as variables or [`NO_VAR`].
    fn arg_list(&mut self, args: &LArray<Arg>) -> (u32, u32) {
        let start = self.args.len() as u32;
        for a in args.iter() {
            let v = match a.view() {
                ArgView::Fvar { fvar_id } => self.var(fvar_id),
                _ => NO_VAR,
            };
            self.args.push(v);
        }
        (start, args.len() as u32)
    }

    /// `collectCode code`'s steps in the declaration `decl`. A run of `let`s (with the `uset`s and
    /// `sset`s between them) is collected from its end: the code that ends it first, then each
    /// `let`'s value, the last one first (iterated, where `collectCode` recurses once a `let`).
    fn compile_code(&mut self, decl: &Name, code: &Code) {
        let mut lets: Vec<(&LetDecl, &Code)> = Vec::new();
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Let { decl: d, k } => {
                    lets.push((d, k));
                    code = k;
                }
                CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => code = k,
                _ => break,
            }
        }
        match code.view() {
            CodeView::Jp { decl: jp, k } => {
                let mark = self.with_params(jp.params());
                self.compile_code(decl, jp.value());
                self.drop_params(mark);
                let key = self.ref_key(RKey::Jp(decl.clone(), jp.fvar_id().clone()));
                self.ops.push(Op::UpdatePm { key });
                self.compile_code(decl, k);
            }
            CodeView::Jmp { fvar_id, args } => {
                let key = self.ref_key(RKey::Jp(decl.clone(), fvar_id.clone()));
                let jp = self.var(fvar_id);
                let (start, len) = self.arg_list(args);
                self.ops.push(Op::Jmp {
                    jp,
                    key,
                    start,
                    len,
                });
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    self.compile_code(
                        decl,
                        crate::compiler::lcnf::impure::emit_util::alt_code(alt),
                    );
                }
            }
            CodeView::Return { .. } | CodeView::Unreach { .. } => {}
            _ => self.ops.push(Op::Unreachable),
        }
        for &(d, k) in lets.iter().rev() {
            self.compile_let_value(d.fvar_id(), d.value());
            // `preserveTailCall`.
            if let (LetValueView::Fap { r#fn, args }, CodeView::Return { fvar_id: ret }) =
                (d.value().view(), k.view())
            {
                if decl == r#fn && d.fvar_id() == ret {
                    let key = self.ref_key(RKey::Decl(r#fn.clone()));
                    let (start, len) = self.arg_list(args);
                    self.ops.push(Op::TailCall {
                        decl: self.decls.len() as u32 - 1,
                        key,
                        start,
                        len,
                    });
                }
            }
        }
    }

    /// `collectLetValue z v`'s steps.
    fn compile_let_value(&mut self, z: &FVarId, v: &LetValue) {
        let zv = self.var(z);
        match v.view() {
            LetValueView::Reset { var, .. } => {
                let x = self.var(var);
                self.ops.push(Op::Own {
                    v: zv,
                    r: FReason::ResetReuse(zv),
                });
                self.ops.push(Op::Own {
                    v: x,
                    r: FReason::ResetReuse(zv),
                });
            }
            LetValueView::Reuse { var, args, .. } => {
                let x = self.var(var);
                self.ops.push(Op::Own {
                    v: zv,
                    r: FReason::ResetReuse(zv),
                });
                self.ops.push(Op::Own {
                    v: x,
                    r: FReason::ResetReuse(zv),
                });
                let (start, len) = self.params_in_scope(args);
                self.ops.push(Op::OwnArgsIfParam { z: zv, start, len });
            }
            LetValueView::Oproj { var, .. } => {
                let x = self.var(var);
                self.ops.push(Op::OwnIf {
                    cond: x,
                    v: zv,
                    r: FReason::ForwardProjectionProp(zv),
                });
                self.ops.push(Op::OwnIf {
                    cond: zv,
                    v: x,
                    r: FReason::BackwardProjectionProp(zv),
                });
            }
            LetValueView::Fap { r#fn, args }
                if is_array_fn(r#fn, "getInternal") || is_array_fn(r#fn, "uget") =>
            {
                self.array_get(zv, args, &[1]);
            }
            LetValueView::Fap { r#fn, args } if is_array_fn(r#fn, "get!Internal") => {
                self.array_get(zv, args, &[1, 2]);
            }
            LetValueView::Fap { r#fn, args } => {
                if !args.is_empty() {
                    let key = self.ref_key(RKey::Decl(r#fn.clone()));
                    let (start, len) = self.arg_list(args);
                    self.ops.push(Op::Fap {
                        z: zv,
                        key,
                        start,
                        len,
                    });
                }
            }
            LetValueView::Ctor { i, args } => {
                let iv = i.view();
                if !(iv.size.is_zero() && iv.usize.is_zero() && iv.ssize.is_zero()) {
                    self.ops.push(Op::Own {
                        v: zv,
                        r: FReason::ConstructorResult(zv),
                    });
                    let (start, len) = self.params_in_scope(args);
                    self.ops.push(Op::OwnArgsIfParam { z: zv, start, len });
                }
            }
            LetValueView::Fvar { fvar_id, args } => {
                let f = self.var(fvar_id);
                self.ops.push(Op::Own {
                    v: zv,
                    r: FReason::FunctionCallResult(zv),
                });
                self.ops.push(Op::Own {
                    v: f,
                    r: FReason::FvarCall(zv),
                });
                let (start, len) = self.arg_list(args);
                self.ops.push(Op::OwnArgs {
                    r: FReason::FvarCall(zv),
                    start,
                    len,
                });
            }
            LetValueView::Pap { args, .. } => {
                self.ops.push(Op::Own {
                    v: zv,
                    r: FReason::FunctionCallResult(zv),
                });
                let (start, len) = self.arg_list(args);
                self.ops.push(Op::OwnArgs {
                    r: FReason::PartialApplication(zv),
                    start,
                    len,
                });
            }
            // `.lit val => if val.isPossibleRef then ownFVar z (.literalResult z)`: nothing releases
            // a literal a jump passes to a borrowed join point parameter.
            LetValueView::Lit { value } if lit_value_is_possible_ref(value) => {
                self.ops.push(Op::Own {
                    v: zv,
                    r: FReason::LiteralResult(zv),
                });
            }
            _ => {}
        }
    }

    /// The arguments `args` that are parameters in scope (`ownArgsIfParam`'s test).
    fn params_in_scope(&mut self, args: &LArray<Arg>) -> (u32, u32) {
        let start = self.args.len() as u32;
        for a in args.iter() {
            if let ArgView::Fvar { fvar_id } = a.view() {
                let v = self.var(fvar_id);
                if self.in_scope[v as usize] {
                    self.args.push(v);
                }
            }
        }
        (start, self.args.len() as u32 - start)
    }

    /// An array read's steps: `z` owned when the argument at each of `idx` is an owned variable
    /// (`args[i]!`, which panics past the arguments).
    fn array_get(&mut self, z: Var, args: &LArray<Arg>, idx: &[usize]) {
        for &i in idx {
            match args.get(i) {
                Some(a) => {
                    if let ArgView::Fvar { fvar_id } = a.view() {
                        let p = self.var(fvar_id);
                        self.ops.push(Op::OwnIf {
                            cond: p,
                            v: z,
                            r: FReason::ForwardProjectionProp(z),
                        });
                    }
                }
                None => self.ops.push(Op::ArgOutOfBounds),
            }
        }
    }

    /// `r` with its subject as Lean's.
    fn reason(&self, r: FReason) -> Reason<'_> {
        let v = |x: Var| &self.vars[x as usize];
        match r {
            FReason::ResetReuse(x) => Reason::ResetReuse(v(x)),
            FReason::ConstructorResult(x) => Reason::ConstructorResult(v(x)),
            FReason::ConstructorArg(x) => Reason::ConstructorArg(v(x)),
            FReason::ForwardProjectionProp(x) => Reason::ForwardProjectionProp(v(x)),
            FReason::BackwardProjectionProp(x) => Reason::BackwardProjectionProp(v(x)),
            FReason::FunctionCallResult(x) => Reason::FunctionCallResult(v(x)),
            FReason::LiteralResult(x) => Reason::LiteralResult(v(x)),
            FReason::FunctionCallArg(x) => Reason::FunctionCallArg(v(x)),
            FReason::FvarCall(x) => Reason::FvarCall(v(x)),
            FReason::PartialApplication(x) => Reason::PartialApplication(v(x)),
            FReason::TailCallPreservation(d) => {
                Reason::TailCallPreservation(&self.decls[d as usize].name)
            }
            FReason::JpArgPropagation(x) => Reason::JpArgPropagation(v(x)),
            FReason::JpTailCallPreservation(x) => Reason::JpTailCallPreservation(v(x)),
            FReason::OwnedAnnotation => Reason::OwnedAnnotation,
        }
    }

    /// `infer.ownFVar` in the step `op`.
    #[inline]
    fn own(&mut self, m: &mut CompilerM<'_>, op: u32, v: Var, r: FReason) -> Res<()> {
        if self.owned[v as usize] {
            return Ok(());
        }
        self.own_core(m, op, v, r)
    }

    #[cold]
    fn own_core(&mut self, m: &mut CompilerM<'_>, op: u32, v: Var, r: FReason) -> Res<()> {
        let blocked = !self.reason(r).is_forced() && self.annotated[v as usize];
        if blocked && self.tracing {
            // Its trace says so again each time the step runs.
            self.always[op as usize] = true;
        }
        if self.tracing {
            let f = &self.vars[v as usize];
            let what = match blocked {
                true => "user annotation blocked owning ",
                false => "own ",
            };
            let msg = crate::m!(what, pp_fvar(m, f)?, ": ", self.reason(r).to_string(m)?);
            let class = COMPILER_INFER_BORROW.get();
            crate::core::rt::trace::add_trace(&mut CompilerTrace(m), class, msg)?;
        }
        if !blocked {
            self.owned[v as usize] = true;
            self.modified = true;
            Self::mark(&mut self.dirty, &self.var_readers[v as usize]);
        }
        Ok(())
    }

    /// `infer.updateParamMap`: a parameter now owned is no longer borrowed.
    fn update_pm(&mut self, key: u32) {
        let k = &self.keys[key as usize];
        if !matches!(k.kind, KeyKind::Map(_)) {
            return;
        }
        let (start, len) = (k.start, k.len);
        for i in start..start + len {
            let s = self.slots[i as usize];
            if s.borrow && self.owned[s.var as usize] {
                self.slots[i as usize].borrow = false;
                self.modified = true;
                Self::mark(&mut self.dirty, &self.key_readers[key as usize]);
            }
        }
    }

    /// `getParamInfo`'s answer for `key`, read: a declaration's signature the first time it is
    /// asked (the error when it has none, at each ask, as `getParamInfo` throws it).
    fn resolve(&mut self, m: &mut CompilerM<'_>, key: u32) -> Res<()> {
        if self.keys[key as usize].resolved {
            return Ok(());
        }
        let KeyKind::Signature(f) = &self.keys[key as usize].kind else {
            unreachable!("a map entry or none is read already")
        };
        let f = f.clone();
        match crate::compiler::lcnf::phase_ext::get_impure_signature(m.inner_mut(), f.clone())?
            .get()
        {
            Some(sig) => {
                let (start, len) = self.push_slots(sig.params());
                let k = &mut self.keys[key as usize];
                (k.start, k.len, k.resolved) = (start, len, true);
                Ok(())
            }
            None => {
                let msg = crate::m!("Failed to find LCNF signature for ", f);
                crate::core::rt::monad_env::throw_error(&mut CompilerTrace(m), msg)
            }
        }
    }

    /// `infer.ownArgsUsingParams` with `key`'s parameters, in the step `op`.
    fn own_args_using_params(
        &mut self,
        m: &mut CompilerM<'_>,
        op: u32,
        key: u32,
        (start, len): (u32, u32),
        r: FReason,
    ) -> Res<()> {
        let (ks, kl) = (self.keys[key as usize].start, self.keys[key as usize].len);
        if len > kl {
            // `ps[i]!` past the parameters panics each time the step runs.
            self.always[op as usize] = true;
        }
        for i in 0..len {
            let a = self.args[(start + i) as usize];
            let owns = if i < kl {
                let s = self.slots[(ks + i) as usize];
                !(s.borrow || s.scalar)
            } else {
                // (the default parameter: owned, its type no scalar)
                crate::compiler_ir::array_get_bang_out_of_bounds(true)
            };
            if owns && a != NO_VAR {
                self.own(m, op, a, r)?;
            }
        }
        Ok(())
    }

    /// `infer.ownParamsUsingArgs` with `key`'s parameters, in the step `op`.
    fn own_params_using_args(
        &mut self,
        m: &mut CompilerM<'_>,
        op: u32,
        key: u32,
        (start, len): (u32, u32),
        r: FReason,
    ) -> Res<()> {
        let (ks, kl) = (self.keys[key as usize].start, self.keys[key as usize].len);
        for i in 0..len {
            let a = self.args[(start + i) as usize];
            if a == NO_VAR {
                // (Compiled Lean asks for `ps[i]!` where it uses it: not for such an argument.)
                continue;
            }
            if i >= kl {
                // `ps[i]!` past the parameters panics each time the step runs.
                self.always[op as usize] = true;
                let default =
                    crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_param(
                        lean_types::lean::compiler::lcnf::basic::Purity::Impure as u8,
                    );
                let p = crate::compiler_ir::array_get_bang_out_of_bounds(Param::from_obj(default));
                if self.owned[a as usize] {
                    let pv = self.var(p.fvar_id());
                    self.own(m, op, pv, r)?;
                }
                continue;
            }
            if self.owned[a as usize] {
                let pv = self.slots[(ks + i) as usize].var;
                self.own(m, op, pv, r)?;
            }
        }
        Ok(())
    }

    /// The step numbered `op`.
    fn exec(&mut self, m: &mut CompilerM<'_>, op: u32) -> Res<()> {
        match self.ops[op as usize] {
            Op::UpdatePm { key } => self.update_pm(key),
            Op::Own { v, r } => self.own(m, op, v, r)?,
            Op::OwnIf { cond, v, r } => {
                if self.owned[cond as usize] {
                    self.own(m, op, v, r)?;
                }
            }
            Op::OwnArgsIfParam { z, start, len } => {
                for j in start..start + len {
                    let a = self.args[j as usize];
                    self.own(m, op, a, FReason::ConstructorArg(z))?;
                }
            }
            Op::OwnArgs { r, start, len } => {
                for j in start..start + len {
                    let a = self.args[j as usize];
                    if a != NO_VAR {
                        self.own(m, op, a, r)?;
                    }
                }
            }
            Op::Fap { z, key, start, len } => {
                self.resolve(m, key)?;
                self.own(m, op, z, FReason::FunctionCallResult(z))?;
                let r = FReason::FunctionCallArg(z);
                self.own_args_using_params(m, op, key, (start, len), r)?;
            }
            Op::TailCall {
                decl,
                key,
                start,
                len,
            } => {
                self.resolve(m, key)?;
                let r = FReason::TailCallPreservation(decl);
                self.own_params_using_args(m, op, key, (start, len), r)?;
            }
            Op::Jmp {
                jp,
                key,
                start,
                len,
            } => {
                self.resolve(m, key)?;
                let r = FReason::JpArgPropagation(jp);
                self.own_args_using_params(m, op, key, (start, len), r)?;
                let r = FReason::JpTailCallPreservation(jp);
                self.own_params_using_args(m, op, key, (start, len), r)?;
            }
            Op::ArgOutOfBounds => {
                let _ = crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased());
            }
            Op::Unreachable => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer.collectCode",
                    "Lean.Compiler.LCNF.InferBorrow",
                    443,
                    61,
                );
            }
        }
        Ok(())
    }

    /// `go`'s owned annotations of `key`'s parameters: a parameter not borrowed whose type is a
    /// possible reference.
    fn own_annotated(&mut self, m: &mut CompilerM<'_>, key: u32) -> Res<()> {
        let (start, len) = (self.keys[key as usize].start, self.keys[key as usize].len);
        for i in start..start + len {
            let s = self.slots[i as usize];
            if !s.borrow && s.possible_ref {
                // Before the steps: every one of them runs first anyway.
                self.own(m, 0, s.var, FReason::OwnedAnnotation)?;
            }
        }
        Ok(())
    }

    /// The fixpoint: every declaration's `collectDecl` again until an iteration changes nothing,
    /// each iteration taking, in order, the steps something they read changed for (all of them the
    /// first time) and those with an effect each time.
    fn run(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        let n = self.ops.len() as u32;
        loop {
            let mut op = 0;
            while op < n {
                let w = (op / 64) as usize;
                let bit = 1u64 << (op % 64);
                if self.dirty[w] & bit != 0 || self.always[op as usize] {
                    self.dirty[w] &= !bit;
                    self.exec(m, op)?;
                }
                op += 1;
            }
            if !self.modified {
                return Ok(());
            }
            self.modified = false;
        }
    }

    /// The fixpoint's borrow flags into `pm`: each entry a parameter of which changed, and a kept
    /// Lean map given each key's last erase and insert again (the last iteration of Lean's updates
    /// every entry the steps update, in their order, and changes none: the map's buckets end as
    /// Lean's).
    fn write_back(&self, pm: &mut PMap) {
        let fresh = |k: &KeyInfo, ps: &LArray<Param>| -> Option<LArray<Param>> {
            let slots = &self.slots[k.start as usize..(k.start + k.len) as usize];
            if ps.iter().zip(slots).all(|(p, s)| p.borrow() == s.borrow) {
                return None;
            }
            Some(LArray::from_vec(
                ps.iter()
                    .zip(slots)
                    .map(|(p, s)| {
                        if p.borrow() == s.borrow {
                            p.clone()
                        } else {
                            p.clone().with_borrow(s.borrow)
                        }
                    })
                    .collect(),
            ))
        };
        for k in &self.keys {
            let KeyKind::Map(rk) = &k.kind else { continue };
            if let Some(ps) = pm.index.get(rk).and_then(|ps| fresh(k, ps)) {
                pm.index.insert(rk.clone(), ps);
            }
        }
        if pm.lean.is_some() {
            for op in &self.ops {
                let Op::UpdatePm { key } = *op else { continue };
                let KeyKind::Map(rk) = &self.keys[key as usize].kind else {
                    continue;
                };
                let ps = pm.index.get(rk).cloned().expect("a map entry");
                pm.erase(rk);
                pm.insert(rk.clone(), ps);
            }
        }
    }
}

/// Core borrow inference returning `PMap` (with `pm.lean` populated only when `keep_lean` is true).
fn infer_core(m: &mut CompilerM<'_>, decls: LArray<Decl>, keep_lean: bool) -> Res<PMap> {
    let tracing =
        crate::core::rt::trace::is_tracing_enabled_for(m.inner(), COMPILER_INFER_BORROW.get());
    let keep_lean_init = keep_lean || tracing;
    let mut pm = mk_init_param_map(m, &decls, keep_lean_init);
    let mut f = Flat::compile(&decls, &pm, tracing);
    // `go`: the parameters already owned by annotation, in Lean's map order when tracing or
    // keeping the Lean map.
    if let Some(lean) = &pm.lean {
        let keys: Vec<u32> = slean_rt::containers::hash_map::raw::fold(
            lean.map().as_obj(),
            Vec::new(),
            |mut acc, k, _| {
                acc.push(f.key_ids[&RKey::of_lean(Key::cast_ref(k))]);
                acc
            },
        );
        for key in keys {
            f.own_annotated(m, key)?;
        }
        if !keep_lean {
            // Lean map was only needed for initial trace order; drop it before the fixpoint.
            pm.lean = None;
        }
    } else {
        for key in 0..f.keys.len() as u32 {
            if matches!(f.keys[key as usize].kind, KeyKind::Map(_)) {
                f.own_annotated(m, key)?;
            }
        }
    }
    f.modified = false;
    f.run(m)?;
    f.write_back(&mut pm);
    Ok(pm)
}

/// `Lean.Compiler.LCNF.infer`: the parameter map of the SCC `decls`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer",
    boxed
)]
pub fn infer(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<ParamMap> {
    Ok(infer_core(m, decls, true)?
        .lean
        .expect("infer_core(keep_lean=true) builds lean ParamMap"))
}

/// Apply inferred borrow annotations from a Rust index directly (spec 023 FR71).
fn apply_index(
    m: &mut CompilerM<'_>,
    decls: LArray<Decl>,
    index: &HashMap<RKey, LArray<Param>>,
) -> Res<LArray<Decl>> {
    let get = |k: &RKey| {
        index
            .get(k)
            .cloned()
            .unwrap_or_else(|| crate::compiler_ir::hash_map_get_bang_missing(LArray::new()))
    };
    let mut out = Vec::with_capacity(decls.len());
    for decl in decls.iter() {
        let DeclValueView::Code { code } = decl.value().view() else {
            out.push(decl.clone());
            continue;
        };
        let sig = decl.to_signature().clone();
        let code = apply_go(m, &get, sig.name(), code)?;
        let ps = update_params(m, sig.params(), &get(&RKey::Decl(sig.name().clone())));
        out.push(
            decl.clone()
                .with_value(DeclValue::code(code))
                .with_to_signature(sig.with_params(ps)),
        );
    }
    Ok(LArray::from_vec(out))
}

/// `Lean.Compiler.LCNF.apply`: the inferred borrow flags applied to the SCC.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.apply",
    boxed
)]
pub fn apply(m: &mut CompilerM<'_>, decls: LArray<Decl>, map: ParamMap) -> Res<LArray<Decl>> {
    let index: HashMap<RKey, LArray<Param>> = slean_rt::containers::hash_map::raw::fold(
        map.map().as_obj(),
        HashMap::default(),
        |mut acc, k, v| {
            acc.insert(
                RKey::of_lean(Key::cast_ref(k)),
                LArray::<Param>::cast_ref(v).clone(),
            );
            acc
        },
    );
    apply_index(m, decls, &index)
}

/// `apply.updateParams` (zipped: the shorter length).
fn update_params(
    m: &mut CompilerM<'_>,
    ps: &LArray<Param>,
    borrows: &LArray<Param>,
) -> LArray<Param> {
    LArray::from_vec(
        ps.iter()
            .zip(borrows.iter())
            .map(|(p, b)| param_update_borrow(m, p, b.borrow()))
            .collect(),
    )
}

/// `apply.go`.
fn apply_go(
    m: &mut CompilerM<'_>,
    get: &impl Fn(&RKey) -> LArray<Param>,
    decl_name: &Name,
    code: &Code,
) -> Res<Code> {
    match code.view() {
        CodeView::Jp { decl, k } => {
            let ps = update_params(
                m,
                decl.params(),
                &get(&RKey::Jp(decl_name.clone(), decl.fvar_id().clone())),
            );
            let v = apply_go(m, get, decl_name, decl.value())?;
            let d = fun_decl_update(m, decl, decl.r#type().clone(), ps, v);
            let k = apply_go(m, get, decl_name, k)?;
            Ok(code_update_jp(code, d, k))
        }
        CodeView::Cases { cases } => {
            let alts = map_alts_code(m, cases.view().alts, |m, c| apply_go(m, get, decl_name, c))?;
            Ok(code_update_alts(code, alts))
        }
        CodeView::Let { k, .. } | CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => {
            let k = apply_go(m, get, decl_name, k)?;
            Ok(code_update_cont(code, k))
        }
        CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => {
            Ok(code.clone())
        }
        _ => {
            crate::compiler::unreachable_unit(
                "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.apply.go",
                "Lean.Compiler.LCNF.InferBorrow",
                157,
                61,
            );
            Ok(crate::compiler::lcnf::basic_ports::entries::default_code(
                lean_types::lean::compiler::lcnf::basic::Purity::Impure,
            ))
        }
    }
}

/// `builtin_initialize registerTraceClass `Compiler.inferBorrow (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.InferBorrow.419080822._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("Compiler.inferBorrow"), true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "InferBorrow"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            419080822,
            2,
        ),
    )
}

/// `inferBorrow`'s `run decls` (`inferBorrow._lam_0`, the closed term's fixed `0` the `forM`
/// loop's start): `infer`, `apply`, then each declaration's `saveImpure`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.inferBorrow._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn infer_borrow_lam_0(m: &mut CompilerM<'_>, start: &Obj, decls: Obj) -> Res<Obj> {
    let decls = LArray::<Decl>::from_obj(decls);
    let pm = infer_core(m, decls.clone(), false)?;
    let decls = apply_index(m, decls, &pm.index)?;
    let start = lean_obj::Nat::cast_ref(start).to_u64().unwrap_or(u64::MAX) as usize;
    for d in decls.iter().skip(start) {
        crate::compiler::lcnf::phase_ext::decl_save_impure(m.inner_mut(), d.clone())?;
    }
    Ok(decls.into_obj())
}

/// `instance : MonadScope InferM where getScope := return (← read).paramSet; withScope f mx :=
/// withReader (fun ctx => { ctx with paramSet := f ctx.paramSet }) mx`: the global, as the compiled
/// initializer builds it. `getScope` is `ReaderT.bind read _lam_0` over `InferM`'s base monad
/// `StateRefT'.instMonad instMonadCompilerM` (the closed term inlines `instMonadCompilerM`'s
/// construction; the global holds the same value), `withScope` the exported `_lam_1`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.instMonadScopeInferM",
    module = "Lean.Compiler.LCNF.InferBorrow"
)]
pub fn inst_monad_scope_infer_m() -> Obj {
    use lean_types::lean::compiler::lcnf::monad_scope::{MonadScope, MonadScopeApi as _};
    let e = || Obj::boxed(0);
    let base = state_ref_t_inst_monad(INST_MONAD_COMPILER_M.get().clone());
    let read = reader_t_read(e(), e(), base.clone());
    let get_scope = reader_t_bind(
        e(),
        e(),
        base,
        e(),
        e(),
        read.into_obj(),
        get_scope_k().into_obj(),
    );
    MonadScope::<Obj>::mk(get_scope.into_obj(), with_scope().into_obj()).into_obj()
}

/// `instMonadScopeInferM._lam_0 ctx`: `getScope`'s continuation, `pure ctx.paramSet` (the
/// `ReaderT`/`StateRefT` arguments after it unused).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.instMonadScopeInferM._lam_0",
    world,
    boxed
)]
pub fn inst_monad_scope_infer_m_lam_0(
    ctx: &Obj,
    _r: &Obj,
    _s: &Obj,
    _cc: &Obj,
    _cs: &Obj,
    _c: &Obj,
    _st: &Obj,
) -> Obj {
    use lean_types::lean::compiler::lcnf::infer_borrow::{Ctx, CtxApi as _};
    lean_obj::closure::est_out(Ok(Ctx::cast_ref(ctx).param_set().clone().into_obj()))
}

/// `instMonadScopeInferM._lam_1 f mx`: `withScope f mx`, `mx` on the context with `paramSet := f
/// ctx.paramSet`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.instMonadScopeInferM._lam_1", erased = [0], world, boxed)]
pub fn inst_monad_scope_infer_m_lam_1(
    f: Obj,
    mx: Obj,
    ctx: &Obj,
    s: &Obj,
    cc: &Obj,
    cs: &Obj,
    c: &Obj,
    st: &Obj,
) -> Obj {
    use lean_types::lean::compiler::lcnf::infer_borrow::{Ctx, CtxApi as _};
    let c0 = Ctx::cast_ref(ctx);
    let ps = lean_obj::closure::Closure::from_obj(f).into_apply1(c0.param_set().clone().into_obj());
    let ctx2 = Ctx::mk(
        c0.decls().clone(),
        c0.curr_decl().clone(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(ps),
    );
    lean_obj::closure::Closure::from_obj(mx).into_apply(vec![
        ctx2.into_obj(),
        s.clone(),
        cc.clone(),
        cs.clone(),
        c.clone(),
        st.clone(),
        Obj::boxed(0),
    ])
}

lean_obj::global! {
    pub static INST_MONAD_COMPILER_M: Obj = "l_Lean_Compiler_LCNF_instMonadCompilerM";
}

lean_obj::import! {
    fn state_ref_t_inst_monad(m: Obj) -> Obj = "l_StateRefT_x27_instMonad___redArg";
    pap fn reader_t_read(rho: Obj, m: Obj, inst: Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
    pap fn reader_t_bind(rho: Obj, m: Obj, inst: Obj, a: Obj, b: Obj, x: Obj, f: Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
    pap fn get_scope_k() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_InferBorrow_0__Lean_Compiler_LCNF_instMonadScopeInferM___lam__0___boxed" / 8;
    pap fn with_scope() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_InferBorrow_0__Lean_Compiler_LCNF_instMonadScopeInferM___lam__1___boxed" / 10;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_compiler_lcnf_inferborrow_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_inferBorrow___lam__0___boxed" / 7;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.inferBorrow", module = "Lean.Compiler.LCNF.InferBorrow")] pub c_l_lean_compiler_lcnf_inferborrow "Lean.Compiler.LCNF.inferBorrow" = {
        let v30_x_1 = nat(0);
        let v32_x_1 = obj(p_l_lean_compiler_lcnf_inferborrow_lam_0_boxed_1(v30_x_1.clone()));
        let v31_x_1 = s("inferBorrow");
        let v32_x_2 = f_l_lean_name_mkstr1(v31_x_1.clone());
        let v32_x_3 = 0u8;
        let v32_x_4 = 2u8;
        let v32_x_5 = nat(0);
        ctor(0, [v32_x_5.clone(), v32_x_2.clone(), v32_x_1.clone()], 3).u8(0, v32_x_4).u8(1, v32_x_4).u8(2, v32_x_3).finish()
    } }
}
