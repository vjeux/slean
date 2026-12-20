//! Port of `Lean.Compiler.LCNF.ElimDeadBranches` (`src/Lean/Compiler/LCNF/ElimDeadBranches.lean`):
//! an abstract interpreter over the `Value` lattice that finds the constructors each variable
//! and function can take, saves the functions' summaries, and drops the `cases` arms no value
//! reaches. `Value`s stay Lean objects (spec 023 FR70): the summaries reach `.olean` files, and
//! each operation returns the objects Lean's returns.

use crate::compiler::lcnf::basic::{
    alt_code, alt_update_code, attach, code_update_alts, code_update_fun, code_update_let,
    map_mono_m,
};
use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::compiler::lcnf::lctx_store::MirrorMap;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeDecl, CodeView, Decl, DeclValue, DeclValueView, LetValue,
    LetValueView, LitValue, LitValueView, Param, Purity,
};
use lean_types::lean::compiler::lcnf::elim_dead_branches::{Value, ValueApi, ValueView};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashSet;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `maxValueDepth`.
const MAX_VALUE_DEPTH: usize = 8;

/// `UnreachableBranches.Value.maxValueDepth := 8`, the constant compiled code reads.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.UnreachableBranches.Value.maxValueDepth",
    module = "Lean.Compiler.LCNF.ElimDeadBranches"
)]
pub fn max_value_depth() -> Nat {
    Nat::small(MAX_VALUE_DEPTH)
}

type Assignment = HashMap<FVarId, Value>;

#[inline]
fn bot() -> Value {
    Value::bot()
}

#[inline]
fn top() -> Value {
    Value::top()
}

#[inline]
fn is_bot(v: &Value) -> bool {
    v.obj().unbox() == Some(0)
}

#[inline]
fn is_top(v: &Value) -> bool {
    v.obj().unbox() == Some(1)
}

/// `Value.beq`.
fn beq(a: &Value, b: &Value) -> bool {
    if a.obj().ptr_eq(b.obj()) {
        return true;
    }
    match (a.view(), b.view()) {
        (ValueView::Bot, ValueView::Bot) | (ValueView::Top, ValueView::Top) => true,
        (ValueView::Ctor { i: i1, vs: vs1 }, ValueView::Ctor { i: i2, vs: vs2 }) => {
            i1.key_eq(i2)
                && vs1.len() == vs2.len()
                && vs1.iter().zip(vs2.iter()).all(|(x, y)| beq(x, y))
        }
        (ValueView::Choice { vs: vs1 }, ValueView::Choice { vs: vs2 }) => {
            let subset =
                |a: &List<Value>, b: &List<Value>| a.iter().all(|x| b.iter().any(|y| beq(x, y)));
            subset(vs1, vs2) && subset(vs2, vs1)
        }
        _ => false,
    }
}

/// `inductValOfCtor`: the inductive type of a constructor (`numCtors`, `isRec`, its name).
struct Induct {
    name: Name,
    num_ctors: usize,
    is_rec: bool,
}

fn find(env: &LeanEnvironment, n: &Name) -> Option<lean_types::lean::declaration::ConstantInfo> {
    crate::env::environment::find_q(env.clone(), n.clone(), false)
        .get()
        .cloned()
}

/// A list's head and tail.
fn uncons(vs: &List<Value>) -> Option<(&Value, &List<Value>)> {
    match vs.view() {
        lean_types::containers::ListView::Cons { head, tail } => Some((head, tail)),
        lean_types::containers::ListView::Nil => None,
    }
}

fn induct_val_of_ctor(ctor_name: &Name, env: &LeanEnvironment) -> Induct {
    let Some(c) = find(env, ctor_name) else {
        unreachable!("inductValOfCtor: not a constant")
    };
    let ConstantInfoView::CtorInfo { val } = c.view() else {
        unreachable!("inductValOfCtor: not a constructor")
    };
    let Some(i) = find(env, val.induct()) else {
        unreachable!("inductValOfCtor: no inductive")
    };
    let ConstantInfoView::InductInfo { val } = i.view() else {
        unreachable!("inductValOfCtor: not an inductive")
    };
    Induct {
        name: val.to_constant_val().name().clone(),
        // `InductiveVal.numCtors`: `ctors.length`.
        num_ctors: val.ctors().len(),
        is_rec: val.is_rec(),
    }
}

fn nat(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |x| x as usize)
}

/// `Array.zipWith (merge env) vs1 vs2`.
fn zip_merge(env: &LeanEnvironment, vs1: &LArray<Value>, vs2: &LArray<Value>) -> LArray<Value> {
    vs1.iter()
        .zip(vs2.iter())
        .map(|(a, b)| merge(env, a, b))
        .collect()
}

/// `addChoice`: fuses `v` into `vs`, merging it into a choice of the same constructor.
fn add_choice(env: &LeanEnvironment, vs: &List<Value>, v: &Value) -> List<Value> {
    let Some((v1, cs)) = uncons(vs) else {
        return List::cons(v.clone(), List::nil());
    };
    match (v1.view(), v.view()) {
        (ValueView::Ctor { i: i1, vs: vs1 }, ValueView::Ctor { i: i2, vs: vs2 }) => {
            if i1.key_eq(i2) {
                List::cons(
                    Value::ctor(i1.clone(), zip_merge(env, vs1, vs2)),
                    cs.clone(),
                )
            } else {
                List::cons(v1.clone(), add_choice(env, cs, v))
            }
        }
        _ => crate::compiler::panic_at(
            List::nil(),
            "Lean.Compiler.LCNF.UnreachableBranches.Value.addChoice",
            "Lean.Compiler.LCNF.ElimDeadBranches",
            92,
            12,
            &format!("invalid addChoice {} into {}", repr_value(v), repr_list(vs)),
        ),
    }
}

/// `toString (repr v)`: `Value.toFormat`, pretty-printed at the default width.
fn repr_value(v: &Value) -> String {
    slean_init::core_data::init::data::format::basic::pretty(
        crate::compiler::lcnf::elim_dead_branches::entries::value_to_format(v.clone()),
        &Nat::from_u64(120),
        Nat::from_u64(0),
        Nat::from_u64(0),
    )
    .as_str()
    .to_string()
}

/// `toString (repr vs)` for a short list (`List.repr` fits on one line).
fn repr_list(vs: &List<Value>) -> String {
    let items: Vec<String> = vs.iter().map(repr_value).collect();
    format!("[{}]", items.join(", "))
}

/// `merge.eligible`: a constructor all of whose arguments are `top`.
fn eligible(v: &Value) -> bool {
    match v.view() {
        ValueView::Ctor { vs, .. } => vs.iter().all(is_top),
        _ => false,
    }
}

/// `merge`: `bot` is neutral, `top` absorbs.
fn merge(env: &LeanEnvironment, v1: &Value, v2: &Value) -> Value {
    let new_value = match (v1.view(), v2.view()) {
        (ValueView::Bot, _) => v2.clone(),
        (_, ValueView::Bot) => v1.clone(),
        (ValueView::Top, _) | (_, ValueView::Top) => top(),
        (ValueView::Ctor { i: i1, vs: vs1 }, ValueView::Ctor { i: i2, vs: vs2 }) => {
            if i1.key_eq(i2) {
                Value::ctor(i1.clone(), zip_merge(env, vs1, vs2))
            } else {
                Value::choice(List::cons(v1.clone(), List::cons(v2.clone(), List::nil())))
            }
        }
        (ValueView::Choice { vs: vs1 }, ValueView::Choice { vs: vs2 }) => {
            let mut acc = vs2.clone();
            for v in vs1.iter() {
                acc = add_choice(env, &acc, v);
            }
            Value::choice(acc)
        }
        (ValueView::Choice { vs }, _) => Value::choice(add_choice(env, vs, v2)),
        (_, ValueView::Choice { vs }) => Value::choice(add_choice(env, vs, v1)),
    };
    match new_value.view() {
        ValueView::Top | ValueView::Bot => new_value,
        ValueView::Choice { vs } => {
            // `cleanup`.
            if vs.iter().all(eligible) {
                let Some((head, _)) = uncons(vs) else {
                    unreachable!("merge.cleanup: an empty choice")
                };
                let ValueView::Ctor { i, .. } = head.view() else {
                    unreachable!("merge.cleanup: not a constructor")
                };
                if induct_val_of_ctor(i, env).num_ctors == vs.len() {
                    return top();
                }
            }
            Value::choice(vs.clone())
        }
        ValueView::Ctor { i, .. } => {
            if eligible(&new_value) && induct_val_of_ctor(i, env).num_ctors == 1 {
                top()
            } else {
                new_value
            }
        }
    }
}

/// `truncate`: a recursive type's constructors occur once per path, and values deeper than
/// `maxValueDepth` become `top`.
fn truncate(env: &LeanEnvironment, v: &Value) -> Value {
    truncate_go(env, v, &FxHashSet::default(), MAX_VALUE_DEPTH)
}

/// `truncate.go v forbiddenTypes remainingDepth`.
fn truncate_go(
    env: &LeanEnvironment,
    v: &Value,
    forbidden: &FxHashSet<FKeyName>,
    remaining: usize,
) -> Value {
    if remaining == 0 {
        return top();
    }
    let remaining = remaining - 1;
    match v.view() {
        ValueView::Ctor { i, vs } => {
            let induct = induct_val_of_ctor(i, env);
            if forbidden.contains(&FKeyName(induct.name.clone())) {
                return top();
            }
            let mut extended;
            let forbidden2 = if induct.is_rec {
                extended = forbidden.clone();
                extended.insert(FKeyName(induct.name.clone()));
                &extended
            } else {
                forbidden
            };
            // `vs.map`: an empty array is returned itself.
            let vs2 = if vs.is_empty() {
                vs.clone()
            } else {
                vs.iter()
                    .map(|x| truncate_go(env, x, forbidden2, remaining))
                    .collect()
            };
            Value::ctor(i.clone(), vs2)
        }
        ValueView::Choice { vs } => {
            let vs2: Vec<Value> = vs
                .iter()
                .map(|x| truncate_go(env, x, forbidden, remaining))
                .collect();
            if vs2.iter().any(|x| beq(x, &top())) {
                top()
            } else {
                Value::choice(List::from_vec(vs2))
            }
        }
        _ => v.clone(),
    }
}

/// A `Name` keyed by Lean's equality, for the forbidden-types set.
#[derive(Clone)]
struct FKeyName(Name);

impl PartialEq for FKeyName {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}

impl Eq for FKeyName {}

impl std::hash::Hash for FKeyName {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.key_hash().hash(h)
    }
}

/// `widening`.
#[inline]
fn widening(env: &LeanEnvironment, v1: &Value, v2: &Value) -> Value {
    if is_top(v1) || is_top(v2) {
        return top();
    }
    if is_bot(v1) && is_bot(v2) {
        return bot();
    }
    truncate(env, &merge(env, v1, v2))
}

/// `containsCtor`: `top` and `bot` may contain anything.
fn contains_ctor(v: &Value, j: &Name) -> bool {
    match v.view() {
        ValueView::Top | ValueView::Bot => true,
        ValueView::Ctor { i, .. } => i.key_eq(j),
        ValueView::Choice { vs } => vs.iter().any(|v| contains_ctor(v, j)),
    }
}

/// `getCtorArgs`.
fn get_ctor_args(v: &Value, j: &Name) -> Option<LArray<Value>> {
    match v.view() {
        ValueView::Ctor { i, vs } => i.key_eq(j).then(|| vs.clone()),
        ValueView::Choice { vs } => vs.iter().find_map(|variant| match variant.view() {
            ValueView::Ctor { i, vs } if i.key_eq(j) => Some(vs.clone()),
            _ => None,
        }),
        _ => None,
    }
}

fn nat_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Nat")),
        LString::new(s),
    )
}

/// `ofNat`: `goSmall`'s `.ctor ``Nat.zero #[]` and ``Nat.succ`` are closed terms of the compiled
/// code, one object each.
fn of_nat(n: &Nat) -> Value {
    let n = nat(n);
    if n > MAX_VALUE_DEPTH {
        return top();
    }
    let mut v = crate::compiler::closed!(Value, Value::ctor(nat_name("zero"), LArray::new()));
    for _ in 0..n {
        let succ = crate::compiler::closed!(Name, nat_name("succ"));
        v = Value::ctor(succ, LArray::from_vec(vec![v]));
    }
    v
}

/// `ofLCNFLit`.
fn of_lcnf_lit(l: &LitValue) -> Value {
    match l.view() {
        LitValueView::Nat { val } => of_nat(val),
        _ => top(),
    }
}

/// `proj`.
fn proj(env: &LeanEnvironment, v: &Value, i: usize) -> Value {
    match v.view() {
        ValueView::Ctor { vs, .. } => vs.get(i).cloned().unwrap_or_else(bot),
        ValueView::Choice { vs } => vs
            .iter()
            .fold(bot(), |r, v| widening(env, &r, &proj(env, v, i))),
        _ => v.clone(),
    }
}

/// `isLiteral`: a tree of constructors.
fn is_literal(v: &Value) -> bool {
    match v.view() {
        ValueView::Ctor { vs, .. } => vs.iter().all(is_literal),
        _ => false,
    }
}

fn is_nat(i: &Name, s: &str) -> bool {
    i.key_eq(&nat_name(s))
}

/// `getLiteral.getNatConstant`.
fn get_nat_constant(v: &Value) -> u64 {
    match v.view() {
        ValueView::Ctor { i, vs } if is_nat(i, "zero") && vs.is_empty() => 0,
        ValueView::Ctor { i, vs } if is_nat(i, "succ") && vs.len() == 1 => {
            get_nat_constant(vs.iter().next().expect("one field")) + 1
        }
        _ => nat(&crate::compiler::panic_at(
            Nat::from_u64(0),
            "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.getLiteral.getNatConstant",
            "Lean.Compiler.LCNF.ElimDeadBranches",
            271,
            9,
            "Not a well formed Nat constant Value",
        )) as u64,
    }
}

/// `getLiteral.go`'s `_x`: one closed term for its three `mkAuxLetDecl` calls.
fn lit_prefix() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_x")))
}

/// `getLiteral.go`.
fn get_literal_go(m: &mut CompilerM<'_>, v: &Value) -> Res<(Vec<CodeDecl>, FVarId)> {
    let ValueView::Ctor { i, vs } = v.view() else {
        unreachable!("getLiteral.go: not a literal")
    };
    if is_nat(i, "zero") && vs.is_empty() {
        let zero =
            crate::compiler::closed!(LetValue, LetValue::lit(LitValue::nat(Nat::from_u64(0))));
        let decl = crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            zero,
            lit_prefix(),
        )?;
        let fvar = decl.fvar_id().clone();
        return Ok((vec![CodeDecl::r#let(decl)], fvar));
    }
    if is_nat(i, "succ") && vs.len() == 1 {
        let val = get_nat_constant(vs.iter().next().expect("one field")) + 1;
        let value = LetValue::lit(LitValue::nat(Nat::from_u64(val)));
        let decl = crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            value,
            lit_prefix(),
        )?;
        let fvar = decl.fvar_id().clone();
        return Ok((vec![CodeDecl::r#let(decl)], fvar));
    }
    let env = m.inner().env();
    let Some(c) = find(&env, i) else {
        unreachable!("getLiteral.go: not a constant")
    };
    let ConstantInfoView::CtorInfo { val: info } = c.view() else {
        unreachable!("getLiteral.go: not a constructor")
    };
    let mut fields = Vec::new();
    for x in vs.iter() {
        fields.push(get_literal_go(m, x)?);
    }
    let mut decls: Vec<CodeDecl> = Vec::new();
    let mut args: Vec<Arg> = vec![Arg::erased(); nat(info.num_params())];
    for (ds, var) in fields {
        decls.extend(ds);
        args.push(Arg::fvar(var));
    }
    let let_val = LetValue::r#const(i.clone(), List::nil(), LArray::from_vec(args));
    let let_decl = crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
        let_val,
        lit_prefix(),
    )?;
    let fvar = let_decl.fvar_id().clone();
    decls.push(CodeDecl::r#let(let_decl));
    Ok((decls, fvar))
}

/// The abstract interpreter's context and state (`InterpContext`, `InterpState`).
struct Interp<'d> {
    env: LeanEnvironment,
    decls: &'d [Decl],
    curr_fn_idx: usize,
    assignments: Vec<Assignment>,
    fun_vals: Vec<Value>,
}

impl Interp<'_> {
    /// Borrowed lookup in the current declaration's assignment (`None` means `bot`).
    #[inline]
    fn find_var_value_ref(&self, var: &FVarId) -> Option<&Value> {
        self.assignments[self.curr_fn_idx].get(var)
    }

    #[inline]
    fn is_var_top(&self, var: &FVarId) -> bool {
        self.find_var_value_ref(var).is_some_and(is_top)
    }

    /// `findVarValue`.
    #[inline]
    fn find_var_value(&self, var: &FVarId) -> Value {
        self.find_var_value_ref(var).cloned().unwrap_or_else(bot)
    }

    /// `findArgValue`.
    #[inline]
    fn find_arg_value(&self, arg: &Arg) -> Value {
        match arg.view() {
            ArgView::Fvar { fvar_id } => self.find_var_value(fvar_id),
            _ => top(),
        }
    }

    /// `modifyAssignment (·.insert var v)`: in place, as Lean's `modify`.
    #[inline]
    fn insert(&mut self, var: &FVarId, v: Value) {
        let slot = &mut self.assignments[self.curr_fn_idx];
        let a = std::mem::replace(slot, HashMapExt::empty());
        *slot = a.insert(var.clone(), v);
    }

    /// `updateVarAssignment`.
    #[inline]
    fn update_var_assignment(&mut self, var: &FVarId, new_val: &Value) {
        let val = self.find_var_value(var);
        let updated = widening(&self.env, &val, new_val);
        self.insert(var, updated);
    }

    /// `updateCurrFnSummary`.
    fn update_curr_fn_summary(&mut self, v: &Value) {
        let i = self.curr_fn_idx;
        if is_top(&self.fun_vals[i]) || is_bot(v) {
            return;
        }
        self.fun_vals[i] = widening(&self.env, v, &self.fun_vals[i]);
    }

    /// `findFunVal?`.
    fn find_fun_val(&self, decl_name: &Name) -> Option<Value> {
        self.decls
            .iter()
            .position(|d| d.to_signature().name().key_eq(decl_name))
            .map(|i| self.fun_vals[i].clone())
    }

    /// `updateFunDeclParamsAssignment`.
    fn update_fun_decl_params_assignment(
        &mut self,
        params: &LArray<Param>,
        args: &LArray<Arg>,
    ) -> bool {
        let mut ret = false;
        for (param, arg) in params.iter().zip(args.iter()) {
            let pid = param.fvar_id();
            if self.is_var_top(pid) {
                continue;
            }
            match arg.view() {
                ArgView::Fvar { fvar_id } => {
                    let Some(arg_val_ref) = self.find_var_value_ref(fvar_id) else {
                        // arg_val is `bot`: `widening(param_val, bot) == param_val` (no change).
                        continue;
                    };
                    if is_bot(arg_val_ref) {
                        continue;
                    }
                    if is_top(arg_val_ref) {
                        self.insert(pid, top());
                        ret = true;
                        continue;
                    }
                    let arg_val = arg_val_ref.clone();
                    let param_val = self.find_var_value(pid);
                    let new_val = widening(&self.env, &param_val, &arg_val);
                    if !beq(&new_val, &param_val) {
                        self.insert(pid, new_val);
                        ret = true;
                    }
                }
                _ => {
                    // Non-fvar arg has value `top`; `pid` is not `top`, so it always widens to `top`.
                    self.insert(pid, top());
                    ret = true;
                }
            }
        }
        // A partial application: the parameters not applied may take anything.
        if params.len() != args.len() {
            for param in params.iter().skip(args.len()) {
                let pid = param.fvar_id();
                ret = self.find_var_value_ref(pid).is_none_or(is_bot);
                self.update_var_assignment(pid, &top());
            }
        }
        ret
    }

    /// `updateFunDeclParamsTop`.
    fn update_fun_decl_params_top(&mut self, params: &LArray<Param>) -> bool {
        let mut ret = false;
        for param in params.iter() {
            let pid = param.fvar_id();
            if !self.is_var_top(pid) {
                self.insert(pid, top());
                ret = true;
            }
        }
        ret
    }

    /// `resetNestedFunDeclParams`.
    fn reset_nested_fun_decl_params(&mut self, mut code: &Code) {
        loop {
            match code.view() {
                CodeView::Let { k, .. } => code = k,
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    for p in decl.params().iter() {
                        self.insert(p.fvar_id(), bot());
                    }
                    code = k;
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        self.reset_nested_fun_decl_params(alt_code(alt));
                    }
                    return;
                }
                _ => return,
            }
        }
    }

    /// `interpCode`.
    fn interp_code(&mut self, m: &mut CompilerM<'_>, mut code: &Code) -> Res<()> {
        loop {
            match code.view() {
                CodeView::Let { decl, k } => {
                    let val = self.interp_let_value(m, decl.value())?;
                    self.update_var_assignment(decl.fvar_id(), &val);
                    if let LetValueView::Fvar { fvar_id, args } = decl.value().view()
                        && let Some(fun_decl) = crate::compiler::lcnf::lctx_store::find_fun_decl(
                            m,
                            Purity::Pure,
                            fvar_id,
                        )
                    {
                        self.interp_fun_call(m, &fun_decl, args)?;
                    }
                    code = k;
                }
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    self.interp_code(m, decl.value())?;
                    code = k;
                }
                CodeView::Jmp { fvar_id, args } => {
                    let jp = match crate::compiler::lcnf::lctx_store::find_fun_decl(
                        m,
                        Purity::Pure,
                        fvar_id,
                    ) {
                        Some(jp) => jp,
                        None => crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            fvar_id.clone(),
                        )?,
                    };
                    for a in args.iter() {
                        self.handle_fun_arg(m, a)?;
                    }
                    return self.interp_fun_call(m, &jp, args);
                }
                CodeView::Cases { cases } => {
                    let discr_val = self.find_var_value(cases.discr());
                    for alt in cases.alts().iter() {
                        match alt.view() {
                            AltView::Alt {
                                ctor_name,
                                params,
                                code: body,
                            } => {
                                if let Some(arg_values) = get_ctor_args(&discr_val, ctor_name) {
                                    for (param, val) in params.iter().zip(arg_values.iter()) {
                                        self.update_var_assignment(param.fvar_id(), val);
                                    }
                                } else {
                                    for param in params.iter() {
                                        self.update_var_assignment(param.fvar_id(), &top());
                                    }
                                }
                                self.interp_code(m, body)?;
                            }
                            AltView::Default { code: body } => self.interp_code(m, body)?,
                            _ => unreachable!("interpCode: an impure alternative"),
                        }
                    }
                    return Ok(());
                }
                CodeView::Return { fvar_id } => {
                    self.handle_fun_var(m, fvar_id)?;
                    let val = self.find_var_value(fvar_id);
                    self.update_curr_fn_summary(&val);
                    return Ok(());
                }
                CodeView::Unreach { .. } => return Ok(()),
                _ => unreachable!("interpCode: impure code"),
            }
        }
    }

    /// `interpCode.interpLetValue`.
    fn interp_let_value(&mut self, m: &mut CompilerM<'_>, let_val: &LetValue) -> Res<Value> {
        Ok(match let_val.view() {
            LetValueView::Lit { value } => of_lcnf_lit(value),
            LetValueView::Proj { idx, r#struct, .. } => match self.find_var_value_ref(r#struct) {
                None => bot(),
                Some(v) if is_top(v) => top(),
                Some(v) if is_bot(v) => bot(),
                Some(v) => proj(&self.env, v, nat(idx)),
            },
            LetValueView::Const {
                decl_name, args, ..
            } => {
                for a in args.iter() {
                    self.handle_fun_arg(m, a)?;
                }
                match crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?.get() {
                    Some(sig) => {
                        // `⟨_, decl⟩`: the pair's second component is a `Decl` of its purity.
                        let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd());
                        if decl.to_signature().params().len() == args.len() {
                            match crate::compiler::lcnf::elim_dead_branches::entries::get_function_summary_q(
                                self.env.clone(),
                                decl_name.clone(),
                            )
                            .get()
                            {
                                Some(v) => v.clone(),
                                None => self.find_fun_val(decl_name).unwrap_or_else(top),
                            }
                        } else {
                            top()
                        }
                    }
                    None => {
                        let Some(c) = find(&self.env, decl_name) else {
                            return Ok(top());
                        };
                        let ConstantInfoView::CtorInfo { val: info } = c.view() else {
                            return Ok(top());
                        };
                        let fields: Vec<&Arg> = args.iter().skip(nat(info.num_params())).collect();
                        if nat(info.num_fields()) == fields.len() {
                            Value::ctor(
                                decl_name.clone(),
                                fields.iter().map(|a| self.find_arg_value(a)).collect(),
                            )
                        } else {
                            top()
                        }
                    }
                }
            }
            LetValueView::Fvar { args, .. } => {
                for a in args.iter() {
                    self.handle_fun_arg(m, a)?;
                }
                // A partial application after the simplifier: nothing is known of its result.
                top()
            }
            LetValueView::Erased => top(),
            _ => unreachable!("interpLetValue: an impure value"),
        })
    }

    /// `interpCode.handleFunArg`.
    #[inline]
    fn handle_fun_arg(&mut self, m: &mut CompilerM<'_>, arg: &Arg) -> Res<()> {
        if let ArgView::Fvar { fvar_id } = arg.view() {
            self.handle_fun_var(m, fvar_id)?;
        }
        Ok(())
    }

    /// `interpCode.handleFunVar`: a function passed along may get any arguments.
    #[inline]
    fn handle_fun_var(&mut self, m: &mut CompilerM<'_>, var: &FVarId) -> Res<()> {
        if let Some(fun_decl) =
            crate::compiler::lcnf::lctx_store::find_fun_decl(m, Purity::Pure, var)
        {
            if self.update_fun_decl_params_top(fun_decl.params()) {
                self.reset_nested_fun_decl_params(fun_decl.value());
                self.interp_code(m, fun_decl.value())?;
            }
        }
        Ok(())
    }

    /// `interpCode.interpFunCall`.
    fn interp_fun_call(
        &mut self,
        m: &mut CompilerM<'_>,
        fun_decl: &lean_types::lean::compiler::lcnf::basic::FunDecl,
        args: &LArray<Arg>,
    ) -> Res<()> {
        if self.update_fun_decl_params_assignment(fun_decl.params(), args) {
            self.reset_nested_fun_decl_params(fun_decl.value());
            self.interp_code(m, fun_decl.value())?;
        }
        Ok(())
    }

    /// `inferStep`: whether a function's value changed.
    fn infer_step(&mut self, m: &mut CompilerM<'_>) -> Res<bool> {
        let decls = self.decls;
        for (idx, decl) in decls.iter().enumerate() {
            if !decl.to_signature().safe() {
                continue;
            }
            let current = self.fun_vals[idx].clone();
            let saved = self.curr_fn_idx;
            self.curr_fn_idx = idx;
            for p in decl.to_signature().params().iter() {
                self.update_var_assignment(p.fvar_id(), &top());
            }
            let r = match decl.value().view() {
                DeclValueView::Code { code } => {
                    let name = decl.to_signature().name().clone();
                    let code = code.clone();
                    crate::core::rt::trace::with_trace_node(
                        &mut CompilerTrace(m),
                        &cls(),
                        crate::core::rt::trace::default_trace_result,
                        |_, _| Ok(crate::m!("Analyzing ", name)),
                        |t| self.interp_code(t.0, &code),
                        true,
                        "",
                    )
                }
                DeclValueView::Extern { .. } => {
                    self.update_curr_fn_summary(&top());
                    Ok(())
                }
            };
            self.curr_fn_idx = saved;
            r?;
            if !beq(&current, &self.fun_vals[idx]) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `inferMain n`.
    fn infer_main_from(&mut self, m: &mut CompilerM<'_>, n0: Nat) -> Res<()> {
        let mut n = n0;
        loop {
            self.assignments = self.decls.iter().map(|_| HashMapExt::empty()).collect();
            if !self.infer_step(m)? {
                return crate::core::rt::trace::trace(&mut CompilerTrace(m), &cls(), || {
                    crate::m!("Termination after ", nat(&n), " steps")
                });
            }
            n = Nat::add(&n, &Nat::from_u64(1));
        }
    }
}

/// A variable's number in its declaration's [`EDecl`].
type EVar = u32;

/// No variable: an argument that is not one (its value is `top`).
const NO_EVAR: EVar = u32::MAX;

/// A local function or join point `findFunDecl?` answers: its parameters (`evars`), its body,
/// and the parameters of the functions nested in it (`resetNestedFunDeclParams`, `evars`).
#[derive(Clone, Copy)]
struct EFun {
    params: (u32, u32),
    body: u32,
    nested: (u32, u32),
}

/// What a jump's `findFunDecl?` answered: the function, or none (`getFunDecl` asked when the jump
/// runs, which throws as Lean's does).
#[derive(Clone, Copy)]
enum EJp {
    Fun(u32),
    Missing(u32),
}

/// A `let`'s value (`interpLetValue`), its objects by index (`lits`, `consts`).
#[derive(Clone, Copy)]
enum EVal {
    Lit(u32),
    Proj { idx: usize, s: EVar },
    Const(u32),
    Fvar,
    Erased,
}

/// A step of `interpCode`; the last step of a body ends it. Argument lists are
/// `args[start..start + len]`.
#[derive(Clone, Copy)]
enum EStep {
    /// `let z := v`, then `interpFunCall` when `v` applies a local function.
    Let {
        z: EVar,
        val: EVal,
        call: Option<u32>,
        args: (u32, u32),
    },
    /// A local function's or join point's declaration: its body interpreted in place.
    Body(u32),
    Jmp {
        jp: EJp,
        args: (u32, u32),
    },
    /// `cases`: its alternatives are `alts[start..start + len]`.
    Cases {
        discr: EVar,
        alts: (u32, u32),
    },
    Return(EVar),
    Unreach,
}

/// An alternative of a `cases`: a constructor's (its name in `names`, its parameters in `evars`)
/// or the default one, and its body.
#[derive(Clone, Copy)]
struct EAlt {
    ctor: Option<(u32, (u32, u32))>,
    body: u32,
}

/// What a constant application's value is, found the first time it runs (`getDecl?`, the
/// summary, the constructor): the environment and the SCC do not change while the pass runs.
#[derive(Clone)]
enum EConstKind {
    Summary(Value),
    SccFun(Option<usize>),
    Top,
    Ctor(usize),
}

struct EConst {
    name: Name,
    args: (u32, u32),
    kind: Option<EConstKind>,
}

/// A declaration of the SCC compiled for the dead-branch pass's fixpoint (spec 023 FR75): its
/// variables numbered, the local function each one names (`findFunDecl?`) resolved, each body a
/// run of steps; its assignment a vector by variable (`None`: absent from Lean's map), with the
/// order each variable entered the iteration's map.
#[derive(Default)]
struct EDecl {
    vars: Vec<FVarId>,
    var_ids: rustc_hash::FxHashMap<FVarId, EVar>,
    var_fun: Vec<Option<u32>>,
    assign: Vec<Option<Value>>,
    order: Vec<EVar>,
    funs: Vec<EFun>,
    fun_ids: rustc_hash::FxHashMap<usize, u32>,
    /// The functions' declarations (kept alive: they are recorded by address).
    fun_objs: Vec<lean_types::lean::compiler::lcnf::basic::FunDecl>,
    bodies: Vec<(u32, u32)>,
    steps: Vec<EStep>,
    alts: Vec<EAlt>,
    args: Vec<EVar>,
    evars: Vec<EVar>,
    lits: Vec<LitValue>,
    names: Vec<Name>,
    consts: Vec<EConst>,
    jps: Vec<FVarId>,
    params: (u32, u32),
    root: Option<u32>,
}

impl EDecl {
    /// The number of variable `x`, given when first met, with the local function it names.
    fn var(&mut self, m: &CompilerM<'_>, x: &FVarId) -> EVar {
        if let Some(&v) = self.var_ids.get(x) {
            return v;
        }
        let v = self.vars.len() as EVar;
        self.vars.push(x.clone());
        self.var_ids.insert(x.clone(), v);
        self.var_fun.push(None);
        self.assign.push(None);
        if let Some(fd) = crate::compiler::lcnf::lctx_store::find_fun_decl(m, Purity::Pure, x) {
            let f = self.fun(m, &fd);
            self.var_fun[v as usize] = Some(f);
        }
        v
    }

    fn var_list<'a>(
        &mut self,
        m: &CompilerM<'_>,
        xs: impl Iterator<Item = &'a FVarId>,
    ) -> (u32, u32) {
        let vs: Vec<EVar> = xs.map(|x| self.var(m, x)).collect();
        let start = self.evars.len() as u32;
        self.evars.extend(&vs);
        (start, vs.len() as u32)
    }

    fn arg_list(&mut self, m: &CompilerM<'_>, args: &LArray<Arg>) -> (u32, u32) {
        let vs: Vec<EVar> = args
            .iter()
            .map(|a| match a.view() {
                ArgView::Fvar { fvar_id } => self.var(m, fvar_id),
                _ => NO_EVAR,
            })
            .collect();
        let start = self.args.len() as u32;
        self.args.extend(&vs);
        (start, vs.len() as u32)
    }

    /// The local function `fd`, compiled once (by its declaration object).
    fn fun(
        &mut self,
        m: &CompilerM<'_>,
        fd: &lean_types::lean::compiler::lcnf::basic::FunDecl,
    ) -> u32 {
        let addr = lean_obj::Value::as_obj(fd).addr();
        if let Some(&f) = self.fun_ids.get(&addr) {
            return f;
        }
        let f = self.funs.len() as u32;
        self.fun_ids.insert(addr, f);
        self.fun_objs.push(fd.clone());
        self.funs.push(EFun {
            params: (0, 0),
            body: 0,
            nested: (0, 0),
        });
        let params = self.var_list(m, fd.params().iter().map(|p| p.fvar_id()));
        let mut nested = Vec::new();
        Self::nested_params(fd.value(), &mut nested);
        let nested = self.var_list(m, nested.iter().copied());
        let body = self.body(m, fd.value());
        self.funs[f as usize] = EFun {
            params,
            body,
            nested,
        };
        f
    }

    /// `resetNestedFunDeclParams`' parameters, in its order.
    fn nested_params<'a>(mut code: &'a Code, out: &mut Vec<&'a FVarId>) {
        loop {
            match code.view() {
                CodeView::Let { k, .. } => code = k,
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    out.extend(decl.params().iter().map(|p| p.fvar_id()));
                    code = k;
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        Self::nested_params(alt_code(alt), out);
                    }
                    return;
                }
                _ => return,
            }
        }
    }

    /// `code`'s steps, as a body.
    fn body(&mut self, m: &CompilerM<'_>, code: &Code) -> u32 {
        let mut local = Vec::new();
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Let { decl, k } => {
                    let z = self.var(m, decl.fvar_id());
                    let (val, call, args) = match decl.value().view() {
                        LetValueView::Lit { value } => {
                            self.lits.push(value.clone());
                            (EVal::Lit(self.lits.len() as u32 - 1), None, (0, 0))
                        }
                        LetValueView::Proj { idx, r#struct, .. } => {
                            let s = self.var(m, r#struct);
                            (EVal::Proj { idx: nat(idx), s }, None, (0, 0))
                        }
                        LetValueView::Const {
                            decl_name, args, ..
                        } => {
                            let args = self.arg_list(m, args);
                            self.consts.push(EConst {
                                name: decl_name.clone(),
                                args,
                                kind: None,
                            });
                            (EVal::Const(self.consts.len() as u32 - 1), None, args)
                        }
                        LetValueView::Fvar { fvar_id, args } => {
                            let args = self.arg_list(m, args);
                            let call = crate::compiler::lcnf::lctx_store::find_fun_decl(
                                m,
                                Purity::Pure,
                                fvar_id,
                            )
                            .map(|fd| self.fun(m, &fd));
                            (EVal::Fvar, call, args)
                        }
                        LetValueView::Erased => (EVal::Erased, None, (0, 0)),
                        _ => unreachable!("interpLetValue: an impure value"),
                    };
                    local.push(EStep::Let { z, val, call, args });
                    code = k;
                }
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    let b = self.body(m, decl.value());
                    local.push(EStep::Body(b));
                    code = k;
                }
                CodeView::Jmp { fvar_id, args } => {
                    let jp = match crate::compiler::lcnf::lctx_store::find_fun_decl(
                        m,
                        Purity::Pure,
                        fvar_id,
                    ) {
                        Some(fd) => EJp::Fun(self.fun(m, &fd)),
                        None => {
                            self.jps.push(fvar_id.clone());
                            EJp::Missing(self.jps.len() as u32 - 1)
                        }
                    };
                    let args = self.arg_list(m, args);
                    local.push(EStep::Jmp { jp, args });
                    break;
                }
                CodeView::Cases { cases } => {
                    let discr = self.var(m, cases.discr());
                    let mut alts = Vec::new();
                    for alt in cases.alts().iter() {
                        alts.push(match alt.view() {
                            AltView::Alt {
                                ctor_name,
                                params,
                                code: body,
                            } => {
                                let ps = self.var_list(m, params.iter().map(|p| p.fvar_id()));
                                self.names.push(ctor_name.clone());
                                let name = self.names.len() as u32 - 1;
                                let body = self.body(m, body);
                                EAlt {
                                    ctor: Some((name, ps)),
                                    body,
                                }
                            }
                            AltView::Default { code: body } => EAlt {
                                ctor: None,
                                body: self.body(m, body),
                            },
                            _ => unreachable!("interpCode: an impure alternative"),
                        });
                    }
                    let start = self.alts.len() as u32;
                    self.alts.extend(&alts);
                    local.push(EStep::Cases {
                        discr,
                        alts: (start, alts.len() as u32),
                    });
                    break;
                }
                CodeView::Return { fvar_id } => {
                    let v = self.var(m, fvar_id);
                    local.push(EStep::Return(v));
                    break;
                }
                CodeView::Unreach { .. } => {
                    local.push(EStep::Unreach);
                    break;
                }
                _ => unreachable!("interpCode: impure code"),
            }
        }
        let start = self.steps.len() as u32;
        self.steps.extend(&local);
        self.bodies.push((start, local.len() as u32));
        self.bodies.len() as u32 - 1
    }

    /// `findVarValue`.
    #[inline]
    fn find_var_value(&self, v: EVar) -> Value {
        self.assign[v as usize].clone().unwrap_or_else(bot)
    }

    #[inline]
    fn is_var_top(&self, v: EVar) -> bool {
        self.assign[v as usize].as_ref().is_some_and(is_top)
    }

    /// `modifyAssignment (·.insert var v)`.
    #[inline]
    fn insert(&mut self, v: EVar, val: Value) {
        let slot = &mut self.assign[v as usize];
        if slot.is_none() {
            self.order.push(v);
        }
        *slot = Some(val);
    }

    /// `updateVarAssignment`.
    fn update_var_assignment(&mut self, env: &LeanEnvironment, v: EVar, new_val: &Value) {
        if let Some(cur) = &self.assign[v as usize] {
            if is_top(cur) || is_bot(new_val) || cur.obj().ptr_eq(new_val.obj()) {
                return;
            }
            let updated = if is_top(new_val) {
                top()
            } else {
                widening(env, cur, new_val)
            };
            self.assign[v as usize] = Some(updated);
            return;
        }
        let updated = if is_bot(new_val) {
            bot()
        } else if is_top(new_val) {
            top()
        } else {
            widening(env, &bot(), new_val)
        };
        self.insert(v, updated);
    }

    /// `updateFunDeclParamsAssignment`.
    fn update_fun_decl_params_assignment(
        &mut self,
        env: &LeanEnvironment,
        f: u32,
        (astart, alen): (u32, u32),
    ) -> bool {
        let (pstart, plen) = self.funs[f as usize].params;
        let mut ret = false;
        for i in 0..plen.min(alen) {
            let pid = self.evars[(pstart + i) as usize];
            if self.is_var_top(pid) {
                continue;
            }
            let a = self.args[(astart + i) as usize];
            if a == NO_EVAR {
                // A value that is not a variable is `top`: `pid`, not `top`, widens to it.
                self.insert(pid, top());
                ret = true;
                continue;
            }
            let Some(arg_val) = &self.assign[a as usize] else {
                continue;
            };
            if is_bot(arg_val) {
                continue;
            }
            if is_top(arg_val) {
                self.insert(pid, top());
                ret = true;
                continue;
            }
            let arg_val = arg_val.clone();
            let param_val = self.find_var_value(pid);
            let new_val = widening(env, &param_val, &arg_val);
            if !beq(&new_val, &param_val) {
                self.insert(pid, new_val);
                ret = true;
            }
        }
        // A partial application: the parameters not applied may take anything.
        if plen != alen {
            for i in alen..plen {
                let pid = self.evars[(pstart + i) as usize];
                ret = self.assign[pid as usize].as_ref().is_none_or(is_bot);
                self.update_var_assignment(env, pid, &top());
            }
        }
        ret
    }

    /// `updateFunDeclParamsTop`.
    fn update_fun_decl_params_top(&mut self, f: u32) -> bool {
        let (start, len) = self.funs[f as usize].params;
        let mut ret = false;
        for i in start..start + len {
            let pid = self.evars[i as usize];
            if !self.is_var_top(pid) {
                self.insert(pid, top());
                ret = true;
            }
        }
        ret
    }

    /// `resetNestedFunDeclParams`.
    fn reset_nested_fun_decl_params(&mut self, f: u32) {
        let (start, len) = self.funs[f as usize].nested;
        for i in start..start + len {
            self.insert(self.evars[i as usize], bot());
        }
    }
}

/// The dead-branch pass's abstract interpreter over its SCC compiled once (spec 023 FR75): each
/// declaration an [`EDecl`]. It takes `interpCode`'s steps in Lean's order with Lean's values;
/// what changes is where they read and write: a variable's value is a vector slot, the local
/// function a variable names was found once, and a constant's summary once, where `interpCode`
/// probed the assignment's hash map and the local context's for each variable each time it ran
/// (a declaration's code runs again at each restart of the fixpoint and each local function's at
/// each call that widens its parameters).
struct EInterp<'d> {
    env: LeanEnvironment,
    decls: &'d [Decl],
    fun_vals: Vec<Value>,
    progs: Vec<EDecl>,
}

impl EInterp<'_> {
    /// `updateCurrFnSummary` of the declaration `d`.
    fn update_curr_fn_summary(&mut self, d: usize, v: &Value) {
        if is_top(&self.fun_vals[d]) || is_bot(v) {
            return;
        }
        self.fun_vals[d] = widening(&self.env, v, &self.fun_vals[d]);
    }

    /// `interpCode` of the body `b` of the declaration `d`.
    fn interp_code(&mut self, m: &mut CompilerM<'_>, d: usize, b: u32) -> Res<()> {
        let (start, len) = self.progs[d].bodies[b as usize];
        for i in start..start + len {
            match self.progs[d].steps[i as usize] {
                EStep::Let { z, val, call, args } => {
                    let v = self.interp_let_value(m, d, val, args)?;
                    self.progs[d].update_var_assignment(&self.env, z, &v);
                    if let Some(f) = call {
                        self.interp_fun_call(m, d, f, args)?;
                    }
                }
                EStep::Body(body) => self.interp_code(m, d, body)?,
                EStep::Jmp { jp, args } => {
                    let f = match jp {
                        EJp::Fun(f) => f,
                        EJp::Missing(j) => {
                            let x = self.progs[d].jps[j as usize].clone();
                            let fd =
                                crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
                                    m,
                                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                                        PURE,
                                    ),
                                    x,
                                )?;
                            self.progs[d].fun(m, &fd)
                        }
                    };
                    for k in args.0..args.0 + args.1 {
                        let a = self.progs[d].args[k as usize];
                        self.handle_fun_arg(m, d, a)?;
                    }
                    return self.interp_fun_call(m, d, f, args);
                }
                EStep::Cases { discr, alts } => {
                    let discr_val = self.progs[d].find_var_value(discr);
                    for k in alts.0..alts.0 + alts.1 {
                        let alt = self.progs[d].alts[k as usize];
                        if let Some((name, (pstart, plen))) = alt.ctor {
                            let env = &self.env;
                            let p = &mut self.progs[d];
                            match get_ctor_args(&discr_val, &p.names[name as usize]) {
                                Some(vals) => {
                                    for (j, val) in (0..plen).zip(vals.iter()) {
                                        let pid = p.evars[(pstart + j) as usize];
                                        p.update_var_assignment(env, pid, val);
                                    }
                                }
                                None => {
                                    for j in 0..plen {
                                        let pid = p.evars[(pstart + j) as usize];
                                        p.update_var_assignment(env, pid, &top());
                                    }
                                }
                            }
                        }
                        self.interp_code(m, d, alt.body)?;
                    }
                    return Ok(());
                }
                EStep::Return(v) => {
                    self.handle_fun_var(m, d, v)?;
                    let val = self.progs[d].find_var_value(v);
                    self.update_curr_fn_summary(d, &val);
                    return Ok(());
                }
                EStep::Unreach => return Ok(()),
            }
        }
        Ok(())
    }

    /// `interpCode.interpLetValue`.
    fn interp_let_value(
        &mut self,
        m: &mut CompilerM<'_>,
        d: usize,
        val: EVal,
        args: (u32, u32),
    ) -> Res<Value> {
        Ok(match val {
            EVal::Lit(l) => of_lcnf_lit(&self.progs[d].lits[l as usize]),
            EVal::Proj { idx, s } => match &self.progs[d].assign[s as usize] {
                None => bot(),
                Some(v) if is_top(v) => top(),
                Some(v) if is_bot(v) => bot(),
                Some(v) => proj(&self.env, v, idx),
            },
            EVal::Const(c) => {
                for k in args.0..args.0 + args.1 {
                    let a = self.progs[d].args[k as usize];
                    self.handle_fun_arg(m, d, a)?;
                }
                let kind = match &self.progs[d].consts[c as usize].kind {
                    Some(kind) => kind.clone(),
                    None => {
                        let kind = self.const_kind(m, d, c)?;
                        self.progs[d].consts[c as usize].kind = Some(kind.clone());
                        kind
                    }
                };
                match kind {
                    EConstKind::Summary(v) => v,
                    EConstKind::SccFun(i) => i.map_or_else(top, |i| self.fun_vals[i].clone()),
                    EConstKind::Top => top(),
                    EConstKind::Ctor(num_params) => {
                        let p = &self.progs[d];
                        let k = &p.consts[c as usize];
                        let fields = (k.args.0 + num_params as u32..k.args.0 + k.args.1)
                            .map(|j| match p.args[j as usize] {
                                NO_EVAR => top(),
                                a => p.find_var_value(a),
                            })
                            .collect();
                        Value::ctor(k.name.clone(), fields)
                    }
                }
            }
            EVal::Fvar => {
                for k in args.0..args.0 + args.1 {
                    let a = self.progs[d].args[k as usize];
                    self.handle_fun_arg(m, d, a)?;
                }
                // A partial application after the simplifier: nothing is known of its result.
                top()
            }
            EVal::Erased => top(),
        })
    }

    /// What the constant application `c` of the declaration `d` evaluates to (`interpLetValue`'s
    /// `.const` case).
    fn const_kind(&mut self, m: &mut CompilerM<'_>, d: usize, c: u32) -> Res<EConstKind> {
        let (name, nargs) = {
            let k = &self.progs[d].consts[c as usize];
            (k.name.clone(), k.args.1 as usize)
        };
        Ok(
            match crate::compiler::lcnf::phase_ext::get_decl_q(m, name.clone())?.get() {
                Some(sig) => {
                    // `⟨_, decl⟩`: the pair's second component is a `Decl` of its purity.
                    let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd());
                    if decl.to_signature().params().len() == nargs {
                        match crate::compiler::lcnf::elim_dead_branches::entries::get_function_summary_q(
                            self.env.clone(),
                            name.clone(),
                        )
                        .get()
                        {
                            Some(v) => EConstKind::Summary(v.clone()),
                            None => EConstKind::SccFun(
                                self.decls
                                    .iter()
                                    .position(|d| d.to_signature().name().key_eq(&name)),
                            ),
                        }
                    } else {
                        EConstKind::Top
                    }
                }
                None => match find(&self.env, &name).as_ref().map(|c| c.view()) {
                    Some(ConstantInfoView::CtorInfo { val: info }) => {
                        let num_params = nat(info.num_params());
                        if nat(info.num_fields()) == nargs.saturating_sub(num_params) {
                            EConstKind::Ctor(num_params.min(nargs))
                        } else {
                            EConstKind::Top
                        }
                    }
                    _ => EConstKind::Top,
                },
            },
        )
    }

    /// `interpCode.handleFunArg`.
    #[inline]
    fn handle_fun_arg(&mut self, m: &mut CompilerM<'_>, d: usize, a: EVar) -> Res<()> {
        if a != NO_EVAR {
            self.handle_fun_var(m, d, a)?;
        }
        Ok(())
    }

    /// `interpCode.handleFunVar`: a function passed along may get any arguments.
    #[inline]
    fn handle_fun_var(&mut self, m: &mut CompilerM<'_>, d: usize, v: EVar) -> Res<()> {
        if let Some(f) = self.progs[d].var_fun[v as usize] {
            if self.progs[d].update_fun_decl_params_top(f) {
                self.progs[d].reset_nested_fun_decl_params(f);
                let body = self.progs[d].funs[f as usize].body;
                self.interp_code(m, d, body)?;
            }
        }
        Ok(())
    }

    /// `interpCode.interpFunCall`.
    fn interp_fun_call(
        &mut self,
        m: &mut CompilerM<'_>,
        d: usize,
        f: u32,
        args: (u32, u32),
    ) -> Res<()> {
        if self.progs[d].update_fun_decl_params_assignment(&self.env, f, args) {
            self.progs[d].reset_nested_fun_decl_params(f);
            let body = self.progs[d].funs[f as usize].body;
            self.interp_code(m, d, body)?;
        }
        Ok(())
    }

    /// `inferStep`: whether a function's value changed.
    fn infer_step(&mut self, m: &mut CompilerM<'_>) -> Res<bool> {
        let decls = self.decls;
        for (idx, decl) in decls.iter().enumerate() {
            if !decl.to_signature().safe() {
                continue;
            }
            let current = self.fun_vals[idx].clone();
            let (start, len) = self.progs[idx].params;
            for i in start..start + len {
                let p = self.progs[idx].evars[i as usize];
                self.progs[idx].update_var_assignment(&self.env, p, &top());
            }
            match self.progs[idx].root {
                Some(root) => {
                    let name = decl.to_signature().name().clone();
                    crate::core::rt::trace::with_trace_node(
                        &mut CompilerTrace(m),
                        &cls(),
                        crate::core::rt::trace::default_trace_result,
                        |_, _| Ok(crate::m!("Analyzing ", name)),
                        |t| self.interp_code(t.0, idx, root),
                        true,
                        "",
                    )?;
                }
                None => self.update_curr_fn_summary(idx, &top()),
            }
            if !beq(&current, &self.fun_vals[idx]) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `inferMain`: each step from empty assignments, until no function's value changes.
    fn infer_main(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        let mut n = 0usize;
        loop {
            for p in &mut self.progs {
                p.assign.iter_mut().for_each(|a| *a = None);
                p.order.clear();
            }
            if !self.infer_step(m)? {
                return crate::core::rt::trace::trace(&mut CompilerTrace(m), &cls(), || {
                    crate::m!("Termination after ", n, " steps")
                });
            }
            n += 1;
        }
    }

    /// Each declaration's final assignment as FR73's mirror of the `Std.HashMap` Lean builds: the
    /// last step's variables inserted in the order they entered it, with their final values (an
    /// insert of a key already there keeps its place, so the buckets are Lean's).
    fn mirrors(&self) -> Vec<MirrorMap> {
        self.progs
            .iter()
            .map(|p| {
                let mut mm = MirrorMap::empty();
                for &v in &p.order {
                    let val = p.assign[v as usize].clone().expect("an entered variable");
                    mm.insert(p.vars[v as usize].clone(), val.into_obj());
                }
                mm
            })
            .collect()
    }
}

/// The SCC `decls` compiled for [`EInterp`].
fn compile_decls(m: &CompilerM<'_>, decls: &[Decl]) -> Vec<EDecl> {
    decls
        .iter()
        .map(|d| {
            let mut p = EDecl::default();
            let sig = d.to_signature();
            p.params = p.var_list(m, sig.params().iter().map(|x| x.fvar_id()));
            if let DeclValueView::Code { code } = d.value().view() {
                p.root = Some(p.body(m, code));
            }
            p
        })
        .collect()
}

/// `Compiler.elimDeadBranches`.
fn cls() -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Compiler")),
        LString::new("elimDeadBranches"),
    )
}

/// `toString n` for a name (`Name.toString`, escaped).
fn name_to_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `toString (repr (← assignment.toArray |>.mapM fun (x, v) => return (toString (← getBinderName
/// x), v)))`: `Array.repr` of `(String × Value)` pairs (`Prod`'s `Format.bracket "(" … ")"`,
/// `String.quote`, `Value.toFormat`), pretty-printed at the default width.
fn assignment_repr(m: &mut CompilerM<'_>, assignment: &Assignment) -> Res<String> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let entries: Vec<(FVarId, Value)> = assignment.fold(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    });
    let sep = || Format::append(Format::text(LString::new(",")), Format::line());
    let join = |items: Vec<Format>| -> Format {
        let mut it = items.into_iter();
        match it.next() {
            None => Format::nil(),
            Some(first) => it.fold(first, |r, x| Format::append(Format::append(r, sep()), x)),
        }
    };
    let f = if entries.is_empty() {
        Format::text(LString::new("#[]"))
    } else {
        let mut items = Vec::new();
        for (x, v) in entries {
            let name = crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(m, x)?;
            let s = LString::new(&name_to_string(&name));
            let quoted = Format::text(slean_init::core_data::init::data::repr::string_quote(s));
            let pair = join(vec![quoted, entries::value_to_format(v)]);
            items.push(slean_init::core_data::init::data::format::basic::bracket(
                LString::new("("),
                pair,
                LString::new(")"),
            ));
        }
        slean_init::core_data::init::data::format::basic::bracket_fill(
            LString::new("#["),
            join(items),
            LString::new("]"),
        )
    };
    Ok(slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::from_u64(120),
        Nat::from_u64(0),
        Nat::from_u64(0),
    )
    .as_str()
    .to_string())
}

/// Borrowed assignment lookup: avoids converting `MirrorMap` to a Lean `Std.HashMap` unless
/// `Compiler.elimDeadBranches` tracing is enabled (spec 023 FR75).
enum AssignmentRef<'a> {
    Mirror(&'a MirrorMap),
    Lean(&'a Assignment),
}

impl<'a> AssignmentRef<'a> {
    #[inline]
    fn get(&self, k: &FVarId) -> Option<&'a Value> {
        match self {
            AssignmentRef::Mirror(m) => m.get(k).map(<Value as lean_obj::Value>::cast_ref),
            AssignmentRef::Lean(m) => m.get(k),
        }
    }
}

/// `elimDead.go`.
fn elim_dead_go(m: &mut CompilerM<'_>, assignment: &AssignmentRef<'_>, code: &Code) -> Res<Code> {
    let mut pending: Vec<(Code, lean_types::lean::compiler::lcnf::basic::LetDecl)> = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                pending.push((c.clone(), decl.clone()));
                c = k.clone();
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                let value = elim_dead_go(m, assignment, decl.value())?;
                let decl2 = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    decl.clone(),
                    decl.r#type().clone(),
                    decl.params().clone(),
                    value,
                )?;
                let k2 = elim_dead_go(m, assignment, k)?;
                break code_update_fun(&c, decl2, k2);
            }
            CodeView::Cases { cases } => {
                let discr_val = assignment.get(cases.discr()).cloned().unwrap_or_else(bot);
                let typ = cases.result_type().clone();
                let alts = map_mono_m(cases.alts(), |alt| {
                    process_alt(m, assignment, cases.discr(), &discr_val, &typ, alt)
                })?;
                break code_update_alts(&c, alts);
            }
            _ => break c.clone(),
        }
    };
    while let Some((node, decl)) = pending.pop() {
        k = code_update_let(&node, decl, k);
    }
    Ok(k)
}

/// `elimDead.go`'s `processAlt`.
fn process_alt(
    m: &mut CompilerM<'_>,
    assignment: &AssignmentRef<'_>,
    discr_fvar: &FVarId,
    discr_val: &Value,
    typ: &Expr,
    alt: &Alt,
) -> Res<Alt> {
    match alt.view() {
        AltView::Alt {
            ctor_name,
            params,
            code: body,
        } => {
            if !contains_ctor(discr_val, ctor_name) {
                if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &cls()) {
                    let discr = crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(
                        m,
                        discr_fvar.clone(),
                    )?;
                    let msg = format!(
                        "Threw away cases {} branch {}",
                        name_to_string(&discr),
                        name_to_string(ctor_name)
                    );
                    crate::core::rt::trace::add_trace(
                        &mut CompilerTrace(m),
                        &cls(),
                        crate::core::rt::message::of_str(&msg),
                    )?;
                }
                crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    alt_code(alt),
                )?;
                return Ok(alt_update_code(alt, Code::unreach(typ.clone())));
            }
            let mut constant_infos = Vec::new();
            for param in params.iter() {
                if let Some(val) = assignment.get(param.fvar_id())
                    && is_literal(val)
                {
                    let literal = get_literal_go(m, &val.clone())?;
                    constant_infos.push((param.clone(), literal));
                }
            }
            if constant_infos.is_empty() {
                return Ok(alt_update_code(alt, elim_dead_go(m, assignment, body)?));
            }
            let mut body = elim_dead_go(m, assignment, body)?;
            let mut subst: HashMap<FVarId, Arg> = HashMapExt::empty();
            for (param, (decls, var)) in constant_infos {
                body = attach(&decls, body);
                subst = subst.insert(param.fvar_id().clone(), Arg::fvar(var));
            }
            let subst = lean_obj::Value::as_obj(&subst);
            let body = crate::compiler::lcnf::compiler_m_ports::entries::replace_fvars(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                body,
                subst,
                false,
            )?;
            Ok(alt_update_code(alt, body))
        }
        AltView::Default { code: body } => {
            Ok(alt_update_code(alt, elim_dead_go(m, assignment, body)?))
        }
        _ => unreachable!("processAlt: an impure alternative"),
    }
}

/// `elimDead`: its trace prints the assignment's entries (binder name, value) with Lean's `repr`
/// built from `MirrorMap::to_lean` when backed by a mirror (spec 023 FR75).
fn elim_dead(m: &mut CompilerM<'_>, assignment: &AssignmentRef<'_>, decl: Decl) -> Res<Decl> {
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &cls()) {
        let repr = match assignment {
            AssignmentRef::Mirror(mm) => {
                let lean_assignment = Assignment::from_obj(mm.to_lean());
                assignment_repr(m, &lean_assignment)?
            }
            AssignmentRef::Lean(a) => assignment_repr(m, a)?,
        };
        let msg = format!(
            "Eliminating {} with {}",
            name_to_string(decl.to_signature().name()),
            repr
        );
        crate::core::rt::trace::add_trace(
            &mut CompilerTrace(m),
            &cls(),
            crate::core::rt::message::of_str(&msg),
        )?;
    }
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(elim_dead_go(m, assignment, code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `Lean.Compiler.LCNF.Decl.elimDeadBranches`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.elimDeadBranches", boxed)]
pub fn decl_elim_dead_branches(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<LArray<Decl>> {
    // Sorted by size so that a restart of `inferStep` mostly re-analyzes small declarations.
    // Names are distinct, so the key orders them totally, as Lean's `qsort` does.
    let mut keyed: Vec<(u64, String, Decl)> = decls
        .iter()
        .map(|d| {
            let size = match d.value().view() {
                DeclValueView::Code { code } => {
                    nat(&crate::compiler::lcnf::basic::code_size(Purity::Pure, code)) as u64
                }
                DeclValueView::Extern { .. } => 0,
            };
            let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                d.to_signature().name().clone(),
                true,
            );
            (size, name.as_str().to_string(), d.clone())
        })
        .collect();
    keyed.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    let decls: Vec<Decl> = keyed.into_iter().map(|(_, _, d)| d).collect();
    let env = m.inner().env();
    let progs = compile_decls(m, &decls);
    let mut interp = EInterp {
        env,
        decls: &decls,
        progs,
        fun_vals: decls
            .iter()
            .map(|d| {
                if d.to_signature().safe() {
                    bot()
                } else {
                    top()
                }
            })
            .collect(),
    };
    let names: Vec<lean_types::lean::message::MessageData> = decls
        .iter()
        .map(|d| crate::core::rt::message::ToMessageData::to_message_data(d.to_signature().name()))
        .collect();
    crate::core::rt::trace::with_trace_node(
        &mut CompilerTrace(m),
        &cls(),
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            let list = crate::data::vocab::message::message_of_list(List::from_vec(names));
            Ok(crate::m!("Analyzing block: ", list))
        },
        |t| interp.infer_main(t.0),
        true,
        "",
    )?;
    let fix = interp.mirrors();
    let EInterp { fun_vals, .. } = interp;
    m.inner_mut().modify_env(|mut env| {
        for (d, v) in decls.iter().zip(fun_vals.iter()) {
            env = crate::compiler::lcnf::elim_dead_branches::entries::add_function_summary(
                env,
                d.to_signature().name().clone(),
                v.clone(),
            );
        }
        env
    });
    let mut out = Vec::with_capacity(decls.len());
    for (d, a) in decls.iter().zip(fix.iter()) {
        out.push(if d.to_signature().safe() {
            elim_dead(m, &AssignmentRef::Mirror(a), d.clone())?
        } else {
            d.clone()
        });
    }
    Ok(LArray::from_vec(out))
}

lean_obj::import! {
    /// `Decl.elimDeadBranches` as a closure over its exported entry (`elimDeadBranches.run`).
    pub pap fn decl_elim_dead_branches_closure() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed" / 6;
}

/// `elimDeadBranches : Pass`: `Decl.elimDeadBranches`, from and to the mono phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.elimDeadBranches",
    module = "Lean.Compiler.LCNF.ElimDeadBranches"
)]
pub fn elim_dead_branches() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        Nat::small(0),
        Phase::Mono,
        Phase::Mono,
        false,
        Name::str(Name::anonymous(), LString::new("elimDeadBranches")),
        lean_obj::Value::into_obj(decl_elim_dead_branches_closure()),
    )
}

/// `ElimDeadBranches.lean`'s `Value` operations and summary extension at Lean's ABI (spec 002
/// FR9). The abstract interpreter's `InterpM` functions are in `interp_entries`.
pub mod entries {
    use super::*;
    use lean_obj::Obj;
    use lean_obj::Value as _;
    use lean_types::init::data::format::basic::Format;
    use lean_types::lean::declaration::InductiveVal;
    use lean_types::lean::environment::PersistentEnvExtension;
    use lean_types::{Option as LOption, Prod};
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    use slean_rt::containers::tree_set::TreeSetExt;

    type Summaries = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Value>;

    mod paps {
        lean_obj::import! {
            /// `findAtSorted?` (exported below), for `findExtEntry?`.
            pub pap fn find_at_sorted() -> lean_obj::closure::Closure =
                "l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___boxed" / 2;
            /// `Value.beq` (exported below), `instBEq`'s function.
            pub pap fn value_beq() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq___boxed" / 2;
            /// `instRepr`'s function (exported below).
            pub pap fn value_repr() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0___boxed" / 2;
        }
    }

    /// `UnreachableBranches.elimDead assignment decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.elimDead", boxed)]
    pub fn elim_dead_entry(m: &mut CompilerM<'_>, assignment: Assignment, decl: Decl) -> Res<Decl> {
        super::elim_dead(m, &super::AssignmentRef::Lean(&assignment), decl)
    }

    /// `elimDead.go assignment code`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.elimDead.go",
        boxed
    )]
    pub fn elim_dead_go_entry(
        m: &mut CompilerM<'_>,
        assignment: &Assignment,
        code: Code,
    ) -> Res<Code> {
        super::elim_dead_go(m, &super::AssignmentRef::Lean(assignment), &code)
    }

    /// `Value.instBEq`: `⟨Value.beq⟩` (a closed term; a one-method class).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.UnreachableBranches.Value.instBEq",
        module = "Lean.Compiler.LCNF.ElimDeadBranches"
    )]
    pub fn value_inst_beq() -> Obj {
        crate::compiler::closed!(Obj, paps::value_beq().into_obj())
    }

    /// `Value.instRepr`: `reprPrec v _ := Value.toFormat v` (a closed term).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.UnreachableBranches.Value.instRepr",
        module = "Lean.Compiler.LCNF.ElimDeadBranches"
    )]
    pub fn value_inst_repr() -> Obj {
        crate::compiler::closed!(Obj, paps::value_repr().into_obj())
    }

    /// `Value.instRepr._lam_0 v prec`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.instRepr._lam_0", boxed)]
    pub fn value_inst_repr_lam_0(v: Obj, _prec: &Obj) -> Obj {
        value_to_format(Value::from_obj(v)).into_obj()
    }

    /// `Value.beq`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.beq", boxed)]
    pub fn value_beq(a: &Value, b: &Value) -> bool {
        beq(a, b)
    }

    /// `Value.toFormat`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.toFormat")]
    pub fn value_to_format(v: Value) -> Format {
        match v.view() {
            ValueView::Bot => crate::compiler::closed!(Format, Format::text(LString::new("⊥"))),
            ValueView::Top => crate::compiler::closed!(Format, Format::text(LString::new("⊤"))),
            ValueView::Ctor { i, vs } => {
                let name = name_format(i);
                if vs.is_empty() {
                    name
                } else {
                    let space =
                        || crate::compiler::closed!(Format, Format::text(LString::new(" ")));
                    let parts: Vec<Format> = vs
                        .iter()
                        .map(|x| Format::append(space(), value_to_format(x.clone())))
                        .collect();
                    slean_init::core_data::init::data::format::basic::paren(Format::append(
                        name,
                        slean_init::core_data::init::data::format::basic::join(List::from_vec(
                            parts,
                        )),
                    ))
                }
            }
            ValueView::Choice { vs } => {
                // `.joinSep (vs.map Value.toFormat) " | "`.
                let sep = crate::compiler::closed!(Format, Format::text(LString::new(" | ")));
                let mut it = vs.iter().map(|x| value_to_format(x.clone()));
                let joined = match it.next() {
                    None => Format::nil(),
                    Some(first) => it.fold(first, |r, x| {
                        Format::append(Format::append(r, sep.clone()), x)
                    }),
                };
                slean_init::core_data::init::data::format::basic::paren(joined)
            }
        }
    }

    /// `format i` (`Name`'s `ToFormat` instance).
    fn name_format(n: &Name) -> Format {
        use lean_types::init::data::format::basic::ToFormatApi;
        let inst = crate::lean_globals::lean::data::format::INST_TO_FORMAT_NAME_LEAN.get();
        Format::from_obj(
            lean_obj::closure::Closure::cast_ref(inst.format()).apply1(n.clone().into_obj()),
        )
    }

    /// `Value.inductValOfCtor ctorName env`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.inductValOfCtor")]
    pub fn induct_val_of_ctor(ctor_name: Name, env: LeanEnvironment) -> InductiveVal {
        let Some(c) = find(&env, &ctor_name) else {
            unreachable!("inductValOfCtor: not a constant")
        };
        let ConstantInfoView::CtorInfo { val } = c.view() else {
            unreachable!("inductValOfCtor: not a constructor")
        };
        let Some(i) = find(&env, val.induct()) else {
            unreachable!("inductValOfCtor: no inductive")
        };
        let ConstantInfoView::InductInfo { val } = i.view() else {
            unreachable!("inductValOfCtor: not an inductive")
        };
        val.clone()
    }

    /// `Value.addChoice env vs v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.addChoice")]
    pub fn add_choice(env: LeanEnvironment, vs: List<Value>, v: Value) -> List<Value> {
        super::add_choice(&env, &vs, &v)
    }

    /// `Value.merge env v1 v2`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.merge")]
    pub fn merge(env: LeanEnvironment, v1: Value, v2: Value) -> Value {
        super::merge(&env, &v1, &v2)
    }

    /// `Value.merge.cleanup env vs`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.merge.cleanup"
    )]
    pub fn merge_cleanup(env: LeanEnvironment, vs: List<Value>) -> Value {
        if vs.iter().all(eligible) {
            let Some((head, _)) = uncons(&vs) else {
                unreachable!("merge.cleanup: an empty choice")
            };
            let ValueView::Ctor { i, .. } = head.view() else {
                unreachable!("merge.cleanup: not a constructor")
            };
            if super::induct_val_of_ctor(i, &env).num_ctors == vs.len() {
                return top();
            }
        }
        Value::choice(vs)
    }

    /// `Value.merge.eligible value`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.merge.eligible",
        boxed
    )]
    pub fn merge_eligible(v: Value) -> bool {
        eligible(&v)
    }

    /// `Value.merge.inductHasNumCtors ctorName env n`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.merge.inductHasNumCtors",
        boxed
    )]
    pub fn merge_induct_has_num_ctors(ctor_name: Name, env: LeanEnvironment, n: &Nat) -> bool {
        n.to_u64() == Some(super::induct_val_of_ctor(&ctor_name, &env).num_ctors as u64)
    }

    /// `Value.truncate env v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.truncate")]
    pub fn truncate(env: LeanEnvironment, v: Value) -> Value {
        super::truncate(&env, &v)
    }

    /// `Value.truncate.go env v forbiddenTypes remainingDepth`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.truncate.go",
        boxed
    )]
    pub fn truncate_go(
        env: LeanEnvironment,
        v: Value,
        forbidden: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        remaining: &Nat,
    ) -> Value {
        let set: FxHashSet<FKeyName> = forbidden.foldl(FxHashSet::default(), |mut acc, n| {
            acc.insert(FKeyName(n.clone()));
            acc
        });
        super::truncate_go(&env, &v, &set, nat(remaining))
    }

    /// `Value.widening env v1 v2`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.widening")]
    pub fn widening(env: LeanEnvironment, v1: Value, v2: Value) -> Value {
        super::widening(&env, &v1, &v2)
    }

    /// `Value.containsCtor v j`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.containsCtor", boxed)]
    pub fn contains_ctor(v: &Value, j: &Name) -> bool {
        super::contains_ctor(v, j)
    }

    /// `Value.getCtorArgs v j`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.getCtorArgs", boxed)]
    pub fn get_ctor_args(v: &Value, j: &Name) -> LOption<LArray<Value>> {
        LOption::from_option(super::get_ctor_args(v, j))
    }

    /// `Value.ofNat n`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.ofNat", boxed)]
    pub fn of_nat(n: &Nat) -> Value {
        super::of_nat(n)
    }

    /// `Value.ofNat.goSmall n` (`Nat.zero` and `Nat.succ` as `ofNat`'s closed terms).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.ofNat.goSmall",
        boxed
    )]
    pub fn of_nat_go_small(n: &Nat) -> Value {
        let mut v = crate::compiler::closed!(Value, Value::ctor(nat_name("zero"), LArray::new()));
        let mut k = n.clone();
        while k.to_u64() != Some(0) {
            let succ = crate::compiler::closed!(Name, nat_name("succ"));
            v = Value::ctor(succ, LArray::from_vec(vec![v]));
            k = Nat::sub(&k, &Nat::from_u64(1));
        }
        v
    }

    /// `Value.ofLCNFLit l`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.ofLCNFLit", boxed)]
    pub fn of_lcnf_lit(l: &LitValue) -> Value {
        super::of_lcnf_lit(l)
    }

    /// `Value.proj env v i`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.proj", boxed)]
    pub fn proj(env: LeanEnvironment, v: &Value, i: &Nat) -> Value {
        super::proj(&env, v, nat(i))
    }

    /// `Value.isLiteral v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.isLiteral", boxed)]
    pub fn is_literal(v: &Value) -> bool {
        super::is_literal(v)
    }

    /// `Value.getLiteral v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.Value.getLiteral", boxed)]
    pub fn get_literal(
        m: &mut CompilerM<'_>,
        v: Value,
    ) -> Res<LOption<Prod<LArray<CodeDecl>, FVarId>>> {
        if !super::is_literal(&v) {
            return Ok(LOption::none());
        }
        let (decls, f) = get_literal_go(m, &v)?;
        Ok(LOption::some(Prod::new(LArray::from_vec(decls), f)))
    }

    /// `Value.getLiteral.getNatConstant v`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.getLiteral.getNatConstant",
        boxed
    )]
    pub fn get_literal_get_nat_constant(v: &Value) -> Nat {
        Nat::from_u64(get_nat_constant(v))
    }

    /// `Value.getLiteral.go v`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.getLiteral.go",
        boxed
    )]
    pub fn get_literal_go_entry(
        m: &mut CompilerM<'_>,
        v: Value,
    ) -> Res<Prod<LArray<CodeDecl>, FVarId>> {
        let (decls, f) = get_literal_go(m, &v)?;
        Ok(Prod::new(LArray::from_vec(decls), f))
    }

    /// `decLt a b`: `Name.quickLt` on the function names.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.decLt",
        boxed
    )]
    pub fn dec_lt(a: &Prod<Name, Value>, b: &Prod<Name, Value>) -> bool {
        slean_rt::containers::name::quick_cmp(a.fst(), b.fst()) == std::cmp::Ordering::Less
    }

    /// `findAtSorted? entries fid`: `entries.binSearch (fid, default) decLt |>.map Prod.snd`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.findAtSorted?",
        boxed
    )]
    pub fn find_at_sorted_q(entries: &LArray<Prod<Name, Value>>, fid: Name) -> LOption<Value> {
        use std::cmp::Ordering::Less;
        let n = entries.len();
        if n == 0 {
            return LOption::none();
        }
        let (mut lo, mut hi) = (0usize, n - 1);
        loop {
            let m = (lo + hi) / 2;
            let a = entries.get(m).expect("in range");
            if slean_rt::containers::name::quick_cmp(a.fst(), &fid) == Less {
                if m < hi {
                    lo = m + 1;
                } else {
                    return LOption::none();
                }
            } else if slean_rt::containers::name::quick_cmp(&fid, a.fst()) == Less {
                if m == 0 || m - 1 < lo {
                    return LOption::none();
                }
                hi = m - 1;
            } else {
                return LOption::some(a.snd().clone());
            }
        }
    }

    fn summaries_ext() -> PersistentEnvExtension<Obj, Prod<Name, Value>, Obj> {
        <PersistentEnvExtension<Obj, Prod<Name, Value>, Obj> as lean_obj::Value>::cast_ref(
            crate::lean_globals::lean::compiler::lcnf::elim_dead_branches::FUNCTION_SUMMARIES_EXT
                .get(),
        )
        .clone()
    }

    /// `addFunctionSummary env fid v`: `functionSummariesExt.addEntry env (fid, v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.addFunctionSummary")]
    pub fn add_function_summary(env: LeanEnvironment, fid: Name, v: Value) -> LeanEnvironment {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        let ext = summaries_ext();
        let async_mode = ext.to_env_extension().async_mode().clone();
        crate::env::typed::persistent_ext_add_entry(
            ext,
            env,
            Prod::new(fid, v),
            &async_mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    }

    /// `getFunctionSummary? env fid`: `findExtEntry? env functionSummariesExt fid findAtSorted?
    /// (·.2.find?)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.getFunctionSummary?")]
    pub fn get_function_summary_q(env: LeanEnvironment, fid: Name) -> LOption<Value> {
        let ext = summaries_ext();
        // `Inhabited (List (Name × Value) × FunctionSummaries)`: its default, `([], {})`.
        let dflt = Prod::new(List::<Obj>::nil().into_obj(), Summaries::empty().into_obj());
        let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(dflt.into_obj());
        // The transient `(·.2.find?)`: its Lean values arrive as arguments.
        let find_in_state = lean_obj::closure::Closure::from_fn_with(vec![], 2, |_, mut args| {
            let n = Name::from_obj(args.pop().expect("a name"));
            let st = Prod::<Obj, Summaries>::from_obj(args.pop().expect("a state"));
            LOption::from_option(st.snd().find(&n).cloned()).into_obj()
        });
        crate::compiler::lcnf::basic_ports::entries::find_ext_entry_q_as::<
            Obj,
            Obj,
            Prod<Name, Value>,
            Value,
        >(
            inst,
            env,
            &ext,
            fid,
            paps::find_at_sorted().into_obj(),
            find_in_state.into_obj(),
        )
    }
}

/// `UnreachableBranches.InterpM`'s functions at Lean's ABI: each builds this module's `Interp`
/// from Lean's `InterpContext`/`InterpState` (the handle), runs it, and writes the state back
/// (also on errors, as `StateRefT` keeps what ran before a throw).
pub mod interp_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value as _};
    use lean_types::lean::compiler::lcnf::basic::FunDecl;
    use lean_types::lean::compiler::lcnf::elim_dead_branches::{
        InterpContextApi, InterpState, InterpStateApi,
    };
    use lean_types::monad::ElimDeadInterpM;

    fn with_interp<R>(
        i: &mut ElimDeadInterpM<'_>,
        f: impl FnOnce(&mut Interp<'_>, &mut CompilerM<'_>) -> Res<R>,
    ) -> Res<R> {
        let ctx = i.ctx().clone();
        let decls: Vec<Decl> = ctx.decls().iter().cloned().collect();
        let st = i.with_state(|s| s.clone());
        let env = i.inner().inner().env().clone();
        let mut it = Interp {
            env,
            decls: &decls,
            curr_fn_idx: nat(ctx.curr_fn_idx()),
            assignments: st.assignments().iter().cloned().collect(),
            fun_vals: st.fun_vals().iter().cloned().collect(),
        };
        let r = f(&mut it, i.inner_mut());
        let st = InterpState::mk(
            LArray::from_vec(it.assignments),
            LArray::from_vec(it.fun_vals),
        );
        i.state().update(|_| st);
        r
    }

    /// `getAssignment`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.getAssignment", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn get_assignment(i: &mut ElimDeadInterpM<'_>) -> Res<Assignment> {
        with_interp(i, |it, _| Ok(it.assignments[it.curr_fn_idx].clone()))
    }

    /// `getFunVal funIdx`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.getFunVal", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_fun_val(i: &mut ElimDeadInterpM<'_>, fun_idx: &Nat) -> Res<Value> {
        with_interp(i, |it, _| Ok(it.fun_vals[nat(fun_idx)].clone()))
    }

    /// `findFunVal? declName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.findFunVal?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn find_fun_val_q(
        i: &mut ElimDeadInterpM<'_>,
        decl_name: &Name,
    ) -> Res<lean_types::Option<Value>> {
        with_interp(i, |it, _| {
            Ok(lean_types::Option::from_option(it.find_fun_val(decl_name)))
        })
    }

    /// `modifyAssignment f`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.modifyAssignment", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn modify_assignment(i: &mut ElimDeadInterpM<'_>, f: Obj) -> Res<()> {
        with_interp(i, |it, _| {
            let k = it.curr_fn_idx;
            let a = std::mem::replace(&mut it.assignments[k], HashMapExt::empty());
            it.assignments[k] = Assignment::from_obj(Closure::cast_ref(&f).apply1(a.into_obj()));
            Ok(())
        })
    }

    /// `findVarValue var`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.findVarValue", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn find_var_value(i: &mut ElimDeadInterpM<'_>, var: &FVarId) -> Res<Value> {
        with_interp(i, |it, _| Ok(it.find_var_value(var)))
    }

    /// `findArgValue arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.findArgValue", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn find_arg_value(i: &mut ElimDeadInterpM<'_>, arg: &Arg) -> Res<Value> {
        with_interp(i, |it, _| Ok(it.find_arg_value(arg)))
    }

    /// `updateVarAssignment var newVal`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.updateVarAssignment", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn update_var_assignment(
        i: &mut ElimDeadInterpM<'_>,
        var: FVarId,
        new_val: Value,
    ) -> Res<()> {
        with_interp(i, |it, _| {
            it.update_var_assignment(&var, &new_val);
            Ok(())
        })
    }

    /// `resetVarAssignment var`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.resetVarAssignment", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn reset_var_assignment(i: &mut ElimDeadInterpM<'_>, var: FVarId) -> Res<()> {
        with_interp(i, |it, _| {
            it.insert(&var, bot());
            Ok(())
        })
    }

    /// `updateCurrFnSummary v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.updateCurrFnSummary", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn update_curr_fn_summary(i: &mut ElimDeadInterpM<'_>, v: Value) -> Res<()> {
        with_interp(i, |it, _| {
            it.update_curr_fn_summary(&v);
            Ok(())
        })
    }

    /// `updateFunDeclParamsAssignment params args`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.UnreachableBranches.updateFunDeclParamsAssignment",
        boxed
    )]
    pub fn update_fun_decl_params_assignment(
        i: &mut ElimDeadInterpM<'_>,
        params: LArray<Param>,
        args: LArray<Arg>,
    ) -> Res<bool> {
        with_interp(i, |it, _| {
            Ok(it.update_fun_decl_params_assignment(&params, &args))
        })
    }

    /// `updateFunDeclParamsTop params`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.updateFunDeclParamsTop", boxed)]
    pub fn update_fun_decl_params_top(
        i: &mut ElimDeadInterpM<'_>,
        params: &LArray<Param>,
    ) -> Res<bool> {
        with_interp(i, |it, _| Ok(it.update_fun_decl_params_top(params)))
    }

    /// `resetNestedFunDeclParams code`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.resetNestedFunDeclParams",
        boxed
    )]
    pub fn reset_nested_fun_decl_params(i: &mut ElimDeadInterpM<'_>, code: Code) -> Res<()> {
        with_interp(i, |it, _| {
            it.reset_nested_fun_decl_params(&code);
            Ok(())
        })
    }

    /// `interpCode code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.interpCode", boxed)]
    pub fn interp_code(i: &mut ElimDeadInterpM<'_>, code: Code) -> Res<()> {
        with_interp(i, |it, m| it.interp_code(m, &code))
    }

    /// `interpCode.handleFunArg arg`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.interpCode.handleFunArg",
        boxed
    )]
    pub fn handle_fun_arg(i: &mut ElimDeadInterpM<'_>, arg: &Arg) -> Res<()> {
        with_interp(i, |it, m| it.handle_fun_arg(m, arg))
    }

    /// `interpCode.handleFunVar var`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.interpCode.handleFunVar",
        boxed
    )]
    pub fn handle_fun_var(i: &mut ElimDeadInterpM<'_>, var: &FVarId) -> Res<()> {
        with_interp(i, |it, m| it.handle_fun_var(m, var))
    }

    /// `interpCode.interpFunCall funDecl args`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.interpCode.interpFunCall",
        boxed
    )]
    pub fn interp_fun_call(
        i: &mut ElimDeadInterpM<'_>,
        decl: FunDecl,
        args: LArray<Arg>,
    ) -> Res<()> {
        with_interp(i, |it, m| it.interp_fun_call(m, &decl, &args))
    }

    /// `interpCode.interpLetValue letVal`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.interpCode.interpLetValue",
        boxed
    )]
    pub fn interp_let_value(i: &mut ElimDeadInterpM<'_>, let_val: LetValue) -> Res<Value> {
        with_interp(i, |it, m| it.interp_let_value(m, &let_val))
    }

    /// `inferStep`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.inferStep", boxed)]
    pub fn infer_step(i: &mut ElimDeadInterpM<'_>) -> Res<bool> {
        with_interp(i, |it, m| it.infer_step(m))
    }

    /// `inferMain n`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.UnreachableBranches.inferMain", boxed)]
    pub fn infer_main(i: &mut ElimDeadInterpM<'_>, n: Nat) -> Res<()> {
        with_interp(i, |it, m| it.infer_main_from(m, n))
    }
}
