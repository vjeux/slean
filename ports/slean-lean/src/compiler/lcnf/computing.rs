//! spec 023 FR127: what may be computed before the code comes to it, found out by going through code in the place of running it.
//!
//! Lean's compiler takes a type class instance out of the branches that use it, so that it's computed once. That's right for one whose
//! computing ends and can't go wrong wherever it's done. Any other has to stay behind the test where the program has it: what a function
//! gives that calls itself behind that test, for one.

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::casts;
use crate::compiler::lcnf::compiler_m::beside_leans;
use crate::compiler::lcnf::depends_on::FVarSet;
use crate::compiler::lcnf::types::{caught, erased_expr, is_erased, is_type_former_type};
use crate::core::rt::core_m::CoreOps as _;
use crate::data::data::name::get_prefix;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, CasesApi as _, Code, CodeView, Decl, DeclApi as _,
    DeclValueView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _, LetValue, LetValueView,
    LitValueView, Param, ParamApi as _, Purity, SignatureApi as _,
};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

type Res<T> = Result<T, Exception>;

/// The function `f` as this phase has it. None if its code isn't known here.
fn decl_of(m: &mut CompilerM<'_>, f: &Name) -> Res<Option<Decl>> {
    let d = crate::compiler::lcnf::phase_ext::get_decl_q(m, f.clone())?;
    Ok(d.get()
        .map(|d| <Decl as lean_obj::Value>::cast_ref(d.snd()).clone()))
}

fn arity(d: &Decl) -> usize {
    d.to_signature().params().len()
}

/// The function that `f` is implemented by.
fn implemented_by(env: &LeanEnvironment, f: &Name) -> Option<Name> {
    use crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q;
    let by = get_implemented_by_q(env.clone(), f.clone());
    by.get().cloned()
}

/// Whether the function `f` is marked as `noncomputable`.
fn has_no_code(env: &LeanEnvironment, f: &Name) -> bool {
    crate::env::env_extension::is_tagged_ref(
        crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT.get(),
        env,
        f,
        &lean_types::lean::environment::AsyncMode::sync(),
    )
}

/// Whether the function `f` is one of the loops that Lean has for arrays (`Array.foldrMUnsafe.fold`, …). They're `unsafe`, since they have no
/// proof that they end, but each goes once through an array.
fn is_a_loop_over_an_array(env: &LeanEnvironment, f: &Name) -> bool {
    let i = crate::env::environment::get_module_idx_for_q(env, f);
    let names = crate::env::environment::header(env).module_names().clone();
    let module = i.get().and_then(|i| i.to_u64()).and_then(|i| {
        let module = names.iter().nth(i as usize);
        module.map(|m| m.to_string())
    });
    // (Whatever else calls itself there without a proof goes once through an array, too: `FloatArray.toList`.)
    matches!(
        module.as_deref(),
        Some("Init.Data.Array.Basic" | "Init.Data.ByteArray.Basic" | "Init.Data.FloatArray.Basic")
    )
}

/// Whether the value of a structure `name` is there only once something else has run: a task's, which may never end, or one that nobody has
/// resolved. Who takes a thunk apart gets its function, and that's asked about like any other.
fn is_waited_for(name: &Name) -> bool {
    name.to_string() == "Task"
}

fn is_constructor(env: &LeanEnvironment, f: &Name) -> bool {
    let info = crate::env::environment::find_q(env.clone(), f.clone(), false);
    matches!(
        info.get().map(|info| info.view()),
        Some(ConstantInfoView::CtorInfo { .. })
    )
}

/// Whether the function `f` is declared as an instance, or as one to make instances with: `abbrev`, `@[instance_reducible]`. (Lean warns of
/// any other function that gives an instance.)
fn is_meant_for_instances(env: &LeanEnvironment, f: &Name) -> bool {
    use lean_types::lean::reducibility_attrs::ReducibilityStatus;
    let status = crate::env::reducibility_attrs::get_reducibility_status_core(env, f);
    crate::meta::instances::is_instance_core(env, f)
        || matches!(
            status,
            ReducibilityStatus::Reducible | ReducibilityStatus::InstanceReducible
        )
}

/// Which instances a function may compute before its code comes to them.
pub(crate) struct Early {
    env: LeanEnvironment,
    function: Name,
    decl: Decl,
    /// Which of its parameters a call finds by itself (`[inst : C α]`).
    params: FVarSet,
    /// The parameters of the function and of its local ones, once they're asked for.
    given: OnceCell<FVarSet>,
    /// The functions that were asked about, and whether all that one's code mentions ends.
    ends: RefCell<FxHashMap<Name, bool>>,
    /// The calls that were asked about, by function and number of arguments, and whether one only puts values together.
    harmless: RefCell<FxHashMap<(Name, usize), bool>>,
}

impl Early {
    pub(crate) fn of(m: &CompilerM<'_>, decl: &Decl) -> Early {
        let env = m.inner().env();
        let function = decl.to_signature().name().clone();
        let mut params = FVarSet::default();
        let info = crate::env::environment::find_q(env.clone(), function.clone(), false);
        let mut ty = info.get().map(crate::data::vocab::declaration::ci_type);
        for p in decl.to_signature().params().iter() {
            let Some(ExprView::ForallE {
                body, binder_info, ..
            }) = ty.as_ref().map(|ty| ty.view())
            else {
                break;
            };
            if binder_info == BinderInfo::InstImplicit {
                params.insert(FKey(p.fvar_id().clone()));
            }
            let body = body.clone();
            ty = Some(body);
        }
        Early {
            env,
            function,
            decl: decl.clone(),
            params,
            given: OnceCell::new(),
            ends: RefCell::default(),
            harmless: RefCell::default(),
        }
    }

    /// Whether the instance `v` is one of them. What a call gives is if the call only puts values together, whichever function it calls; and
    /// if its function is meant for instances ([`is_meant_for_instances`]) and the call is sure to end: whoever wrote it meant what it gives
    /// to be computed anywhere. So is what a parameter gives that a call finds by itself (`[inst : ∀ a, C a]`). Whether what comes from a
    /// parameter ends is for whoever calls. What a function gives that this run compiles isn't one: its code isn't there yet.
    pub(crate) fn may_be(&self, m: &mut CompilerM<'_>, v: &LetValue) -> Res<bool> {
        use crate::core::original_const_kind::was_originally_defn;
        let mut given: Vec<Arg> = Vec::new();
        let mut v = v.clone();
        let f = loop {
            let next = match v.view() {
                // (what a function was given together with its name comes before what it's given by that name)
                LetValueView::Const {
                    decl_name, args, ..
                } => {
                    given.splice(0..0, args.iter().cloned());
                    break decl_name.clone();
                }
                LetValueView::Fvar { fvar_id, args } => {
                    given.splice(0..0, args.iter().cloned());
                    if given.is_empty() || self.params.contains(&FKey(fvar_id.clone())) {
                        return Ok(true);
                    }
                    // (a variable that's another name of a function)
                    crate::compiler::lcnf::compiler_m_ports::find_let_value(
                        m,
                        Purity::Pure,
                        fvar_id,
                    )
                }
                // (a field, or something that's there)
                _ => return Ok(given.is_empty()),
            };
            match next {
                Some(value) => v = value,
                None => return Ok(false),
            }
        };
        if given.is_empty() || is_constructor(&self.env, &f) {
            return Ok(true);
        }
        if self.is_compiled_here(&f) {
            return Ok(false);
        }
        // (Lean asks none of this, so nothing of it's left)
        beside_leans(m, |m| {
            let call = (f, given.len());
            let known = self.harmless.borrow().get(&call).copied();
            let harmless = match known {
                Some(known) => known,
                None => {
                    let known = is_harmless(m, &call.0, call.1)?;
                    self.harmless.borrow_mut().insert(call.clone(), known);
                    known
                }
            };
            let f = call.0;
            Ok(harmless
                || is_meant_for_instances(&self.env, &f)
                    && was_originally_defn(self.env.clone(), f.clone())
                    && self.is_sure_to_end(m, &f, &given)?)
        })
    }

    /// Whether `x` is a parameter, of the function or of a local one: whether what it holds ends is for whoever calls.
    fn is_given(&self, x: &FVarId) -> bool {
        let given = self.given.get_or_init(|| {
            let mut all = FVarSet::default();
            add_params(self.decl.to_signature().params().as_slice(), &mut all);
            if let DeclValueView::Code { code } = self.decl.value().view() {
                local_params(code, &mut all);
            }
            all
        });
        given.contains(&FKey(x.clone()))
    }

    fn is_compiled_here(&self, f: &Name) -> bool {
        *f == self.function || casts::is_compiled_here(f)
    }

    /// Whether the call `f given` ends, by going through it with what's known of `given` here.
    fn is_sure_to_end(&self, m: &mut CompilerM<'_>, f: &Name, given: &[Arg]) -> Res<bool> {
        let mut look = Look::at_the_end(self);
        let mut here = Vars {
            is_here: true,
            ..Vars::default()
        };
        said(
            look.args(m, given, &mut here)
                .and_then(|given| look.call(m, f, &given)),
        )
    }

    /// Whether whatever the functions `fs` do ends if what they're given does: neither they nor any function that their code mentions, or
    /// the code of those, calls itself without a proof that it ends. One that's only mentioned counts as well: it's a value that something
    /// else can call.
    fn all_end(&self, m: &mut CompilerM<'_>, mut fs: Vec<Name>) -> Res<bool> {
        let mut seen: FxHashMap<Name, bool> = FxHashMap::default();
        while let Some(f) = fs.pop() {
            if seen.contains_key(&f) {
                continue;
            }
            let known = self.ends.borrow().get(&f).copied();
            let ends = match known {
                Some(ends) => ends,
                None => {
                    seen.insert(f.clone(), true);
                    self.mentions(m, &f, &mut fs)?
                }
            };
            if !ends {
                // (which of the others come to it isn't known)
                self.ends.borrow_mut().insert(f, false);
                return Ok(false);
            }
        }
        // (none of them comes to one that may never end, or that would have been found)
        self.ends.borrow_mut().extend(seen);
        Ok(true)
    }

    /// Adds the functions that the code of `f` mentions to `all`. No if `f` itself may never end.
    fn mentions(&self, m: &mut CompilerM<'_>, f: &Name, all: &mut Vec<Name>) -> Res<bool> {
        if let Some(by) = implemented_by(&self.env, f) {
            all.push(by);
            return Ok(true);
        }
        let Some(d) = decl_of(m, f)? else {
            return Ok(true);
        };
        if self.may_go_on(f, &d) {
            return Ok(false);
        }
        // (C code ends, but for what waits. Of code that another module keeps to itself no more is known than whether that one may go on. It
        // counts as ending.)
        let DeclValueView::Code { code } = d.value().view() else {
            return Ok(!waits_in_c(f));
        };
        let mut of = Mentions::default();
        of.code(code);
        all.extend(of.functions);
        Ok(!of.waits)
    }

    /// Whether the function `f` calls itself without a proof that it ends (`partial`, `partial_fixpoint`, `unsafe`), or isn't known yet.
    fn may_go_on(&self, f: &Name, d: &Decl) -> bool {
        let without_a_proof = || {
            !d.to_signature().safe() && !is_a_loop_over_an_array(&self.env, f)
                || crate::compiler::lcnf::to_decl::may_be_by_partial_fixpoint(&self.env, f)
        };
        self.is_compiled_here(f) || d.recursive() && without_a_proof()
    }
}

/// Whether the function `f`, whose code is in C, waits for a task or another thread.
fn waits_in_c(f: &Name) -> bool {
    matches!(
        f.to_string().as_str(),
        "Task.get" | "IO.wait" | "IO.waitAny"
    )
}

fn add_params(params: &[Param], all: &mut FVarSet) {
    all.extend(params.iter().map(|p| FKey(p.fvar_id().clone())));
}

/// Adds the parameters of the local functions in `code` to `all`.
fn local_params(code: &Code, all: &mut FVarSet) {
    let mut code = code;
    loop {
        code = match code.view() {
            CodeView::Let { k, .. } => k,
            CodeView::Fun { decl, k } => {
                add_params(decl.params().as_slice(), all);
                local_params(decl.value(), all);
                k
            }
            CodeView::Jp { decl, k } => {
                local_params(decl.value(), all);
                k
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    local_params(crate::compiler::lcnf::basic::alt_code(alt), all);
                }
                return;
            }
            _ => return,
        };
    }
}

/// What code mentions: functions, and variables. `bound` are its own ones.
#[derive(Default)]
struct Mentions {
    functions: Vec<Name>,
    variables: Vec<FVarId>,
    bound: FVarSet,
    /// Something in it waits for a task.
    waits: bool,
}

impl Mentions {
    fn code(&mut self, code: &Code) {
        let mut code = code;
        loop {
            code = match code.view() {
                CodeView::Let { decl, k } => {
                    self.bound.insert(FKey(decl.fvar_id().clone()));
                    self.value(decl.value());
                    k
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    self.bound.insert(FKey(decl.fvar_id().clone()));
                    self.function(decl);
                    k
                }
                CodeView::Jmp { args, .. } => {
                    self.args(args.as_slice());
                    return;
                }
                CodeView::Cases { cases } => {
                    self.waits |= is_waited_for(cases.type_name());
                    self.variables.push(cases.discr().clone());
                    for alt in cases.alts().iter() {
                        if let AltView::Alt { params, .. } = alt.view() {
                            self.params(params.iter());
                        }
                        self.code(crate::compiler::lcnf::basic::alt_code(alt));
                    }
                    return;
                }
                CodeView::Return { fvar_id } => {
                    self.variables.push(fvar_id.clone());
                    return;
                }
                _ => return,
            };
        }
    }

    fn function(&mut self, d: &FunDecl) {
        self.params(d.params().iter());
        self.code(d.value());
    }

    fn params<'a>(&mut self, params: impl Iterator<Item = &'a Param>) {
        self.bound.extend(params.map(|p| FKey(p.fvar_id().clone())));
    }

    fn value(&mut self, v: &LetValue) {
        match v.view() {
            LetValueView::Const {
                decl_name, args, ..
            } => {
                self.functions.push(decl_name.clone());
                self.args(args.as_slice());
            }
            LetValueView::Fvar { fvar_id, args } => {
                self.variables.push(fvar_id.clone());
                self.args(args.as_slice());
            }
            LetValueView::Proj {
                type_name,
                r#struct,
                ..
            } => {
                self.waits |= is_waited_for(type_name);
                self.variables.push(r#struct.clone());
            }
            _ => {}
        }
    }

    fn args(&mut self, args: &[Arg]) {
        let variables = args.iter().filter_map(|a| match a.view() {
            ArgView::Fvar { fvar_id } => Some(fvar_id.clone()),
            _ => None,
        });
        self.variables.extend(variables);
    }
}

/// Whether a value of the type `ty` can be a function, or hold one.
fn can_hold_a_function(m: &mut CompilerM<'_>, ty: &Expr) -> Res<bool> {
    if is_erased(ty) || is_type_former_type(ty) {
        return Ok(false);
    }
    let r = crate::compiler::lcnf::to_decl::run_meta(m.inner_mut(), |m| {
        crate::compiler::lcnf::one_object::is_one_value(m, ty)
    });
    match r {
        Ok(is_one) => Ok(!is_one),
        Err(e) if caught(&e) => Ok(true),
        Err(e) => Err(e),
    }
}

/// How many values this goes through, and how many calls are inside of each other, before it says that nobody knows.
const VALUES: u32 = 10_000;
const CALLS: u32 = 100;
/// The largest array that's made without its elements.
const PLACES: u64 = 1024;

/// What's known of a value.
#[derive(Clone)]
enum Known {
    /// A constructor's, with its fields.
    Made(Name, Rc<[Known]>),
    /// A function, one that lacks arguments among them. Making it runs nothing.
    Function(Rc<Function>),
    Number(Nat),
    /// One of this type.
    Of(Expr),
    /// One of the type that the code says, whichever that is.
    AsSaid,
    /// Whatever it is: if it's a function, or holds one, that ends.
    Ends,
    /// The same, and it's what this gives.
    EndsAs(Rc<Later>),
    /// Whatever it is.
    Any,
}

impl Known {
    fn ends_as(gives: Way) -> Known {
        let value = OnceCell::new();
        Known::EndsAs(Rc::new(Later { gives, value }))
    }
}

/// A value that's found out where somebody has to know it.
struct Later {
    gives: Way,
    value: OnceCell<Known>,
}

enum Way {
    /// A call of the function.
    Call(Name, Vec<Known>),
    /// A call of a function that's a value.
    Apply(Known, Vec<Known>),
    /// This field of a value of the structure.
    Field(Known, Name, usize),
}

struct Function {
    code: FunctionCode,
    /// The arguments that it has already.
    given: Vec<Known>,
}

#[derive(Clone)]
enum FunctionCode {
    Named(Name),
    /// A local function, with the variables around it.
    Local(FunDecl, Rc<Vars>),
}

/// Why this ends without an answer.
enum Stop {
    /// The code does more, or nobody knows what.
    More,
    Error(Exception),
}

impl From<Exception> for Stop {
    fn from(e: Exception) -> Stop {
        Stop::Error(e)
    }
}

type Does<T> = Result<T, Stop>;

fn more<T>() -> Does<T> {
    Err(Stop::More)
}

/// Whether there's an answer.
fn said(r: Does<Known>) -> Res<bool> {
    match r {
        Ok(_) => Ok(true),
        Err(Stop::Error(e)) if !caught(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// Whether calling the function `f` with `args` arguments, of the types that it takes, only puts values together.
fn is_harmless(m: &mut CompilerM<'_>, f: &Name, args: usize) -> Res<bool> {
    let args = vec![Known::AsSaid; args];
    said(Look::new().call(m, f, &args))
}

/// The variables of the code at hand.
#[derive(Clone, Default)]
struct Vars {
    values: FxHashMap<FKey, Known>,
    joins: FxHashMap<FKey, FunDecl>,
    /// The code that's compiled now is around it.
    is_here: bool,
}

impl Vars {
    fn set(&mut self, x: &FVarId, known: Known) {
        self.values.insert(FKey(x.clone()), known);
    }

    fn bind<'a>(&mut self, params: impl Iterator<Item = &'a Param>, known: Vec<Known>) {
        for (p, known) in params.zip(known) {
            self.set(p.fvar_id(), known);
        }
    }
}

/// Goes through code.
struct Look<'e> {
    values: u32,
    calls: u32,
    /// Asked is whether the code ends, by what this knows of functions. Without it, whether the code does no more than put values together.
    ends: Option<&'e Early>,
}

impl<'e> Look<'e> {
    fn new() -> Look<'e> {
        Look {
            values: VALUES,
            calls: CALLS,
            ends: None,
        }
    }

    fn at_the_end(ends: &'e Early) -> Look<'e> {
        Look {
            ends: Some(ends),
            ..Look::new()
        }
    }

    fn code(&mut self, m: &mut CompilerM<'_>, code: &Code, vars: &mut Vars) -> Does<Known> {
        let mut code = code.clone();
        loop {
            let next = match code.view() {
                CodeView::Let { decl, k } => {
                    let known = self.value(m, decl, vars)?;
                    vars.set(decl.fvar_id(), known);
                    k.clone()
                }
                CodeView::Fun { decl, k } => {
                    // (one without parameters is a value)
                    if decl.params().is_empty() {
                        return more();
                    }
                    let known = self.local(decl, vars);
                    vars.set(decl.fvar_id(), known);
                    k.clone()
                }
                CodeView::Jp { decl, k } => {
                    vars.joins
                        .insert(FKey(decl.fvar_id().clone()), decl.clone());
                    k.clone()
                }
                CodeView::Jmp { fvar_id, args } => {
                    let Some(join) = vars.joins.get(&FKey(fvar_id.clone())).cloned() else {
                        return more();
                    };
                    self.count()?;
                    let known = self.args(m, args.as_slice(), vars)?;
                    vars.bind(join.params().iter(), known);
                    join.value().clone()
                }
                CodeView::Return { fvar_id } => return self.get(m, fvar_id, vars),
                CodeView::Cases { cases } if is_waited_for(cases.type_name()) => return more(),
                CodeView::Cases { cases } => {
                    let of = self.get(m, cases.discr(), vars)?;
                    let alts = cases.alts();
                    let alt = match &self.itself(m, &of)? {
                        Known::Made(ctor, _) => alts.iter().find(|alt| match alt.view() {
                            AltView::Alt { ctor_name, .. } => ctor_name == ctor,
                            _ => true,
                        }),
                        // (an alternative that's missing beside another one is a case that can't be where the code stands)
                        _ if has_one_constructor(m, cases.type_name()) => alts.get(0),
                        _ => alts.get(0).filter(|alt| {
                            alts.len() == 1 && matches!(alt.view(), AltView::Default { .. })
                        }),
                    };
                    match alt {
                        Some(alt) => self.enter(m, cases, alt, &of, vars)?,
                        None => return self.whichever(m, cases, &of, vars),
                    }
                }
                _ => return more(),
            };
            code = next;
        }
    }

    /// The code of the alternative `alt` of `cases`, whose value is `of`, once its fields have their names.
    fn enter(
        &mut self,
        m: &mut CompilerM<'_>,
        cases: &Cases,
        alt: &Alt,
        of: &Known,
        vars: &mut Vars,
    ) -> Does<Code> {
        if let AltView::Alt { params, .. } = alt.view() {
            let fields = (0..params.len())
                .map(|i| self.field(m, of, cases.type_name(), i, cases.discr()))
                .collect::<Does<_>>()?;
            vars.bind(params.iter(), fields);
        }
        Ok(crate::compiler::lcnf::basic::alt_code(alt).clone())
    }

    /// `cases`, where nobody knows which alternative it is: whether each one ends.
    fn whichever(
        &mut self,
        m: &mut CompilerM<'_>,
        cases: &Cases,
        of: &Known,
        vars: &Vars,
    ) -> Does<Known> {
        if self.ends.is_none() {
            return more();
        }
        let mut gives = Known::Ends;
        for alt in cases.alts().iter() {
            self.count()?;
            let mut vars = vars.clone();
            let code = self.enter(m, cases, alt, of, &mut vars)?;
            if matches!(code.view(), CodeView::Unreach { .. }) {
                continue;
            }
            let known = self.code(m, &code, &mut vars)?;
            if !self.ends(m, &[known])? {
                gives = Known::Any;
            }
        }
        Ok(gives)
    }

    /// One more value.
    fn count(&mut self) -> Does<()> {
        match self.values.checked_sub(1) {
            Some(left) => {
                self.values = left;
                Ok(())
            }
            None => more(),
        }
    }

    fn get(&mut self, m: &mut CompilerM<'_>, x: &FVarId, vars: &mut Vars) -> Does<Known> {
        if let Some(known) = vars.values.get(&FKey(x.clone())) {
            return Ok(known.clone());
        }
        match self.ends {
            Some(ends) if vars.is_here => {
                let known = self.around(m, ends, x, vars)?;
                vars.set(x, known.clone());
                Ok(known)
            }
            _ => more(),
        }
    }

    /// What's known of a variable around the call that's asked about. (It's computed already, whatever that does.)
    fn around(
        &mut self,
        m: &mut CompilerM<'_>,
        ends: &Early,
        x: &FVarId,
        vars: &mut Vars,
    ) -> Does<Known> {
        use crate::compiler::lcnf::compiler_m::find_param;
        use crate::compiler::lcnf::compiler_m_ports::{find_fun_decl, find_let_decl};
        if ends.is_given(x) {
            return Ok(Known::Ends);
        }
        if let Some(d) = find_fun_decl(m, Purity::Pure, x) {
            return Ok(self.local(&d, vars));
        }
        let ty = if let Some(d) = find_let_decl(m, Purity::Pure, x) {
            match self.value(m, &d, vars) {
                Err(Stop::More) => Some(d.r#type().clone()),
                known => return known,
            }
        } else {
            // (an alternative's field, or a join point's parameter)
            find_param(m, Purity::Pure, x).map(|p| p.r#type().clone())
        };
        Ok(match ty {
            Some(ty) if !can_hold_a_function(m, &ty)? => Known::Ends,
            _ => Known::Any,
        })
    }

    fn args(&mut self, m: &mut CompilerM<'_>, args: &[Arg], vars: &mut Vars) -> Does<Vec<Known>> {
        let mut known = Vec::with_capacity(args.len());
        for a in args {
            known.push(match a.view() {
                ArgView::Fvar { fvar_id } => self.get(m, fvar_id, vars)?,
                ArgView::Erased | ArgView::Type { .. } => Known::Of(erased_expr()),
            });
        }
        Ok(known)
    }

    /// The local function `d`. (What it does is only asked where it's called.)
    fn local(&self, d: &FunDecl, vars: &Vars) -> Known {
        let around = self.ends.map(|_| vars.clone()).unwrap_or_default();
        Known::Function(Rc::new(Function {
            code: FunctionCode::Local(d.clone(), Rc::new(around)),
            given: Vec::new(),
        }))
    }

    fn value(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl, vars: &mut Vars) -> Does<Known> {
        self.count()?;
        match decl.value().view() {
            LetValueView::Lit { value } => Ok(match value.view() {
                LitValueView::Nat { val } => Known::Number(val.clone()),
                _ => Known::Of(decl.r#type().clone()),
            }),
            LetValueView::Erased => Ok(Known::Of(erased_expr())),
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let of = self.get(m, r#struct, vars)?;
                let Some(idx) = idx.to_u64().filter(|_| !is_waited_for(type_name)) else {
                    return more();
                };
                self.field(m, &of, type_name, idx as usize, r#struct)
            }
            LetValueView::Fvar { fvar_id, args } => {
                let of = self.get(m, fvar_id, vars)?;
                let args = self.args(m, args.as_slice(), vars)?;
                self.apply(m, of, args)
            }
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => {
                if is_type_former_type(decl.r#type()) {
                    return Ok(Known::Of(erased_expr()));
                }
                if args.is_empty() && decl_of(m, decl_name)?.is_none_or(|d| arity(&d) == 0) {
                    return self.constant(m, decl_name, us);
                }
                let args = self.args(m, args.as_slice(), vars)?;
                self.call(m, decl_name, &args)
            }
            _ => more(),
        }
    }

    /// The value of the constant `c`. (It's computed as the program starts, or by whoever needs it first.)
    fn constant(
        &mut self,
        m: &mut CompilerM<'_>,
        c: &Name,
        us: &lean_types::List<lean_types::lean::level::Level>,
    ) -> Does<Known> {
        use crate::compiler::lcnf::infer_type::infer_const_type;
        if self.ends.is_none() {
            return Ok(Known::Of(infer_const_type(m, c, us)?));
        }
        match self.call(m, c, &[]) {
            Err(Stop::More) => Ok(Known::Any),
            known => known,
        }
    }

    /// Field `i` of the value `of` of the structure `name` (`x` is its variable).
    fn field(
        &mut self,
        m: &mut CompilerM<'_>,
        of: &Known,
        name: &Name,
        i: usize,
        x: &FVarId,
    ) -> Does<Known> {
        use crate::compiler::lcnf::infer_type::infer_proj_type_of;
        match of {
            Known::AsSaid | Known::Ends | Known::Any => Ok(of.clone()),
            Known::EndsAs(_) => Ok(Known::ends_as(Way::Field(of.clone(), name.clone(), i))),
            Known::Made(ctor, fields) => match fields.get(i) {
                Some(field) if get_prefix(ctor) == *name => Ok(field.clone()),
                _ => more(),
            },
            Known::Of(_) | Known::Number(_) if self.ends.is_some() => Ok(Known::Ends),
            Known::Of(ty) => {
                let f = crate::data::vocab::expr::get_app_fn(ty);
                if !matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == name) {
                    return more();
                }
                let lctx = crate::compiler::lcnf::infer_type::empty_lctx();
                let i = lean_obj::Nat::small(i);
                Ok(Known::Of(infer_proj_type_of(m, &lctx, name, &i, x, ty)?))
            }
            Known::Function(_) | Known::Number(_) => more(),
        }
    }

    /// Whether each of `values`, if it's a function or holds one, ends.
    fn ends(&mut self, m: &mut CompilerM<'_>, values: &[Known]) -> Does<bool> {
        let Some(ends) = self.ends else {
            return Ok(false);
        };
        for known in values {
            let yes = match known {
                Known::Ends | Known::EndsAs(_) | Known::Number(_) | Known::Of(_) => true,
                Known::Any | Known::AsSaid => false,
                Known::Made(_, fields) => self.ends(m, fields)?,
                Known::Function(f) => {
                    self.ends(m, &f.given)?
                        && match &f.code {
                            FunctionCode::Named(f) => ends.all_end(m, vec![f.clone()])?,
                            FunctionCode::Local(d, around) => {
                                let mut of = Mentions::default();
                                of.function(d);
                                if of.waits {
                                    return Ok(false);
                                }
                                let mut around = Vars::clone(around);
                                let mut uses = Vec::new();
                                for x in &of.variables {
                                    if !of.bound.contains(&FKey(x.clone())) {
                                        uses.push(self.get(m, x, &mut around)?);
                                    }
                                }
                                ends.all_end(m, of.functions)? && self.ends(m, &uses)?
                            }
                        }
                }
            };
            self.count()?;
            if !yes {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `of args`, for a value `of`.
    fn apply(&mut self, m: &mut CompilerM<'_>, of: Known, args: Vec<Known>) -> Does<Known> {
        if args.is_empty() {
            return Ok(of);
        }
        match &of {
            Known::Ends if self.ends(m, &args)? => Ok(Known::Ends),
            Known::EndsAs(_) if self.ends(m, &args)? => Ok(Known::ends_as(Way::Apply(of, args))),
            Known::EndsAs(_) => {
                let of = self.itself(m, &of)?;
                self.apply(m, of, args)
            }
            Known::Function(f) if self.ends.is_some() => {
                let all: Vec<Known> = f.given.iter().cloned().chain(args).collect();
                match &f.code {
                    FunctionCode::Named(f) => self.call(m, f, &all),
                    FunctionCode::Local(d, around) => {
                        let code = (f.code.clone(), d.params().as_slice(), d.value());
                        self.run(m, code, Vars::clone(around), &all)
                    }
                }
            }
            _ => more(),
        }
    }

    /// Goes through the code of a function with these parameters and with `args`.
    fn run(
        &mut self,
        m: &mut CompilerM<'_>,
        (function, params, code): (FunctionCode, &[Param], &Code),
        mut vars: Vars,
        args: &[Known],
    ) -> Does<Known> {
        let Some((now, then)) = args.split_at_checked(params.len()) else {
            return Ok(Known::Function(Rc::new(Function {
                code: function,
                given: args.to_vec(),
            })));
        };
        let Some(calls) = self.calls.checked_sub(1) else {
            return more();
        };
        self.calls = calls;
        vars.bind(params.iter(), now.to_vec());
        let known = self.code(m, code, &mut vars);
        self.calls += 1;
        self.apply(m, known?, then.to_vec())
    }

    /// `f args`.
    fn call(&mut self, m: &mut CompilerM<'_>, f: &Name, args: &[Known]) -> Does<Known> {
        use lean_types::lean::declaration::ConstructorValApi as _;
        let env = m.inner().env();
        if let Some(by) = implemented_by(&env, f) {
            return match self.ends {
                Some(_) => self.call(m, &by, args),
                None => more(),
            };
        }
        let info = crate::env::environment::find_q(env, f.clone(), false);
        if let Some(ConstantInfoView::CtorInfo { val }) = info.get().map(|i| i.view()) {
            let (Some(params), Some(fields)) =
                (val.num_params().to_u64(), val.num_fields().to_u64())
            else {
                return more();
            };
            let (params, all) = (params as usize, (params + fields) as usize);
            let is_builtin = crate::compiler::lcnf::util::is_runtime_builtin_type(val.induct());
            if args.len() >= all && !is_builtin {
                return Ok(Known::Made(f.clone(), args[params..all].into()));
            }
            if args.len() >= all {
                return self.held(m, args);
            }
        }
        match f.to_string().as_str() {
            "Array.mkEmpty" | "Array.emptyWithCapacity" | "Array.replicate"
                if self.ends.is_none() =>
            {
                let small =
                    matches!(args.get(1), Some(Known::Number(n)) if *n <= Nat::from_u64(PLACES));
                return match small {
                    true => Ok(Known::Of(erased_expr())),
                    false => more(),
                };
            }
            "Array.push" if self.ends.is_none() => return Ok(Known::Of(erased_expr())),
            "Array.push" | "Array.replicate" => return self.held(m, args),
            // (it's its last argument)
            "Quot.mk" | "Quot.lcInv" if args.len() == 3 => return Ok(args[2].clone()),
            _ => {}
        }
        let Some(d) = decl_of(m, f)? else {
            // (There's no code for it here. If it's marked as one that has none, nobody runs it: the compiler refuses a program that's left with
            // a call of it. Any other ends if what it's given does.)
            let nobody_runs = self.ends.is_some_and(|ends| has_no_code(&ends.env, f));
            return match nobody_runs || self.ends(m, args)? {
                true => Ok(Known::Ends),
                false => more(),
            };
        };
        let named = FunctionCode::Named(f.clone());
        if args.len() < arity(&d) {
            return Ok(Known::Function(Rc::new(Function {
                code: named,
                given: args.to_vec(),
            })));
        }
        if let Some(ends) = self.ends {
            if ends.all_end(m, vec![f.clone()])? && self.ends(m, args)? {
                return Ok(Known::ends_as(Way::Call(f.clone(), args.to_vec())));
            }
            if ends.may_go_on(f, &d) {
                return more();
            }
        }
        if args.len() > arity(&d) && self.ends.is_none() {
            return more();
        }
        self.through(m, f, &d, args)
    }

    /// Goes through the code of the function `f`, which is `d`, with `args`.
    fn through(
        &mut self,
        m: &mut CompilerM<'_>,
        f: &Name,
        d: &Decl,
        args: &[Known],
    ) -> Does<Known> {
        let DeclValueView::Code { code } = d.value().view() else {
            return more();
        };
        let params = d.to_signature().params().as_slice();
        let code = (FunctionCode::Named(f.clone()), params, code);
        self.run(m, code, Vars::default(), args)
    }

    /// The value `of` itself, as far as code says which one it is.
    fn itself(&mut self, m: &mut CompilerM<'_>, of: &Known) -> Does<Known> {
        let Known::EndsAs(later) = of else {
            return Ok(of.clone());
        };
        let Some(calls) = self.calls.checked_sub(1) else {
            return Ok(Known::Ends);
        };
        self.calls = calls;
        let mut value = later.value.get().cloned().unwrap_or_else(|| of.clone());
        while let Known::EndsAs(next) = value {
            value = match self.found(m, &next.gives) {
                Ok(Known::Any | Known::AsSaid) | Err(Stop::More) => Known::Ends,
                Ok(found) => found,
                Err(e) => return Err(e),
            };
        }
        self.calls += 1;
        let _ = later.value.set(value.clone());
        Ok(value)
    }

    fn found(&mut self, m: &mut CompilerM<'_>, gives: &Way) -> Does<Known> {
        match gives {
            Way::Call(f, args) => match decl_of(m, f)? {
                Some(d) => self.through(m, f, &d, args),
                None => more(),
            },
            Way::Apply(of, args) => {
                let of = self.itself(m, of)?;
                self.apply(m, of, args.clone())
            }
            Way::Field(of, name, i) => match self.itself(m, of)? {
                Known::Made(ctor, fields) if get_prefix(&ctor) == *name => {
                    fields.get(*i).cloned().map_or_else(more, Ok)
                }
                _ => more(),
            },
        }
    }

    /// A value that holds `values`, and only that.
    fn held(&mut self, m: &mut CompilerM<'_>, values: &[Known]) -> Does<Known> {
        if self.ends.is_none() {
            return more();
        }
        Ok(match self.ends(m, values)? {
            true => Known::Ends,
            false => Known::Any,
        })
    }
}

fn has_one_constructor(m: &CompilerM<'_>, name: &Name) -> bool {
    use lean_types::lean::declaration::InductiveValApi as _;
    let info = crate::env::environment::find_q(m.inner().env(), name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::InductInfo { val }) => val.ctors().iter().count() == 1,
        _ => false,
    }
}
