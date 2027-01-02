//! How compiled code is called (spec 046 FR17).
//!
//! A function takes the parameters that C has of it one by one. One kind doesn't: the boxed version of a function of
//! more than 16 parameters, which is the code of its closures, takes a pointer to all of them (`lean_object**`), as
//! Lean's C backend compiles it and `lean_apply_<n>` calls it.
//!
//! [`Convention`] says how a function is called, and only this file looks at what decides it. Whoever defines a
//! function, calls one or makes a closure of one has it from here. A call takes its arguments as [`Passed`], which only
//! this file makes, so none can be written that forgets the array.

use super::given::{Crossed, Given, Passing};
use super::{Callee, Jit, NOTRAP, Translator, abi_param};
use crate::abi;
use crate::code::intern;
use crate::name::Name;
use crate::types::{Arg, Callable, Expr, FnBody, Instr, IrType, Param, Terminal};
use cranelift_codegen::ir::{self, AbiParam, InstBuilder as _, types};
use cranelift_codegen::isa::CallConv;
use cranelift_module::ModuleRelocTarget;
use std::rc::Rc;

/// How a function is called.
#[derive(Clone)]
pub(super) struct Convention {
    sig: Rc<ir::Signature>,
    /// Whether it's a C function that an extern names, which doesn't have the extern's erased parameters.
    c_function: bool,
    /// Whether its arguments are an array, whose address `sig` has.
    array: bool,
    /// Whether a call of it, a function's last instruction, is to be a jump where it can be one: not of C code that may be a macro of its header, or
    /// another compiler's.
    to_jump_to: bool,
}

/// Whether the code of a closure takes its `n` arguments as one array.
fn takes_array(n: usize) -> bool {
    n > abi::LEAN_CLOSURE_MAX_ARGS
}

/// Whether the function `name`, whose `has` parameters are objects, takes them as `lean_apply_<n>` passes `n` of them:
/// of more than 16 parameters only a boxed version has the array.
pub(crate) fn takes_as_passed(name: &Name, has: usize, n: usize) -> bool {
    has_array(name, has) == takes_array(n)
}

/// Whether the function `name` takes its `n` parameters, those that C has, as one array.
fn has_array(name: &Name, n: usize) -> bool {
    takes_array(n) && name.last_str() == Some("_boxed")
}

/// The calls that end `b`: `let x := f ys; ret x`, those of its join points and its alternatives, too.
pub(super) fn calls_at_ends(b: &FnBody) -> Vec<&Expr> {
    let mut found = Vec::new();
    let mut bodies = vec![b];
    while let Some(b) = bodies.pop() {
        for i in &b.instrs {
            if let Instr::Jdecl(_, _, b) = i {
                bodies.push(b);
            }
        }
        match (&b.term, b.instrs.last()) {
            (Terminal::Case { alts, .. }, _) => bodies.extend(alts.iter().map(|a| a.body())),
            (Terminal::Ret(Arg::Var(x)), Some(Instr::Vdecl(y, _, call))) if x == y => {
                found.push(call)
            }
            _ => {}
        }
    }
    found
}

impl Convention {
    /// The convention of the code that computes a constant, of signature `sig`, which has no parameters.
    pub(super) fn of_constant(sig: ir::Signature) -> Convention {
        assert!(sig.params.is_empty(), "a constant with parameters");
        Convention {
            sig: Rc::new(sig),
            c_function: false,
            array: false,
            to_jump_to: false,
        }
    }

    pub(super) fn sig(&self) -> &ir::Signature {
        &self.sig
    }

    /// Whether the code has the parameter `p` of the function's declaration.
    pub(super) fn has(&self, p: &Param) -> bool {
        !matches!(p.ty, IrType::Void) && !(self.c_function && matches!(p.ty, IrType::Erased))
    }

    /// The convention of a package's C function that is called like this: a jump to it is as good as one to a function of ours.
    pub(super) fn jumped_to(self) -> Convention {
        Convention {
            to_jump_to: true,
            ..self
        }
    }

    /// The convention of its internal entry, which returns a constructor's number and `leaves` fields in registers
    /// (spec 046 FR3).
    pub(super) fn returning(mut self, leaves: usize) -> Convention {
        let sig = Rc::make_mut(&mut self.sig);
        sig.call_conv = CallConv::Tail;
        sig.returns = vec![AbiParam::new(types::I64); 1 + leaves];
        self
    }

    pub(super) fn takes_an_array(&self) -> bool {
        self.array
    }

    /// Whether it takes its arguments one by one by Cranelift's `tail` convention, from which one function can jump to any other of that convention.
    pub(super) fn is_tail(&self) -> bool {
        self.sig.call_conv == CallConv::Tail && !self.array
    }

    /// Whether the function declared `d`, which is called like this, can be a closure's code: `lean_apply_<n>` passes
    /// it objects, which it owns, and above 16 an array of them.
    pub(super) fn is_a_closures(&self, d: &impl Callable) -> bool {
        let object = |t: &IrType| !t.is_scalar() && !matches!(t, IrType::Void);
        !self.c_function
            && self.array == takes_array(d.params().len())
            && object(d.result_type())
            && d.params().iter().all(|p| !p.borrow && object(&p.ty))
    }
}

impl Jit {
    /// How the function declared `d` is called; with `c_function`, the C function that this extern names.
    pub(super) fn convention(&self, d: &impl Callable, c_function: bool) -> Convention {
        let mut how = Convention {
            sig: Rc::new(self.m_ref().make_signature()),
            c_function,
            array: false,
            to_jump_to: !c_function,
        };
        let types = d.params().iter().filter(|p| how.has(p)).map(|p| &p.ty);
        let mut params: Vec<AbiParam> = types.map(abi_param).collect();
        if has_array(d.name(), params.len()) {
            how.array = true;
            params = vec![AbiParam::new(types::I64)];
        }
        let sig = Rc::make_mut(&mut how.sig);
        sig.params = params;
        sig.returns.push(abi_param(d.result_type()));
        if !c_function && self.tail_compatible(sig) {
            sig.call_conv = CallConv::Tail;
        }
        how
    }

    /// How many bytes of the stack a function of ours with the parameters `ps` is given, which are passed one by one.
    pub(super) fn on_the_stack(&self, ps: &[Param]) -> usize {
        let there = ps.iter().filter(|p| !matches!(p.ty, IrType::Void));
        let params: Vec<AbiParam> = there.map(|p| abi_param(&p.ty)).collect();
        let passing = Passing::of(self.m_ref().isa());
        passing.map_or(0, |passing| Given::of(passing, &params).bytes())
    }

    /// How the boxed version of a function of `n` parameters is called where another compiler may have compiled it.
    pub(super) fn boxed_convention(&self, n: usize) -> Convention {
        let mut sig = self.m_ref().make_signature();
        let array = takes_array(n);
        sig.params = vec![AbiParam::new(types::I64); if array { 1 } else { n }];
        sig.returns.push(AbiParam::new(types::I64));
        Convention {
            sig: Rc::new(sig),
            c_function: false,
            array,
            to_jump_to: false,
        }
    }

    /// How a function of the runtime that takes `n` objects and gives one is called: C code, but a jump to it is as good as one to ours.
    pub(super) fn runtime_convention(&self, n: usize) -> Convention {
        let mut sig = self.m_ref().make_signature();
        sig.params = vec![AbiParam::new(types::I64); n];
        sig.returns.push(AbiParam::new(types::I64));
        Convention {
            sig: Rc::new(sig),
            c_function: false,
            array: false,
            to_jump_to: true,
        }
    }

    /// spec 046 FR10: whether a compiled Lean function of signature `s` takes Cranelift's `tail`
    /// calling convention, from which a function jumps to one of any other signature (`return_call`): on
    /// x86-64 with the System V convention, when every argument of `s` is passed in a register (at
    /// most six integers and eight floats) and it returns one value. There `tail` passes the
    /// arguments, returns the value and preserves the registers exactly as System V does, so that
    /// C and Rust code, closures and the interpreter call these functions as before
    /// (`tail_conv_is_system_v_for_register_arguments` holds it). Any other function has C's convention and jumps by that
    /// ([`Translator::makes_room_for_jumps`]).
    fn tail_compatible(&self, s: &ir::Signature) -> bool {
        let isa = self.m_ref().isa();
        if isa.name() != "x64" || isa.default_call_conv() != CallConv::SystemV {
            return false;
        }
        let ints = s.params.iter().filter(|p| p.value_type.is_int()).count();
        let floats = s.params.iter().filter(|p| p.value_type.is_float()).count();
        ints + floats == s.params.len() && ints <= 6 && floats <= 8 && s.returns.len() == 1
    }
}

/// The arguments of a call as they are passed.
pub(super) struct Passed(Vec<ir::Value>);

/// What a call goes to.
pub(super) enum Target {
    Function(ir::FuncRef),
    At(ir::Value),
}

impl Translator<'_, '_> {
    /// `args`, one for each parameter that the code called as `how` has, as they are passed.
    pub(super) fn pass(&mut self, how: &Convention, args: Vec<ir::Value>) -> Passed {
        Passed(match how.array {
            true => vec![self.spill(&args)],
            false => args,
        })
    }

    /// The arguments `ys` of the function declared `d`, which is called as `how`, as they are passed.
    pub(super) fn pass_args(&mut self, how: &Convention, d: &impl Callable, ys: &[Arg]) -> Passed {
        let has = d.params().iter().zip(ys).filter(|(p, _)| how.has(p));
        let args = has.map(|(_, y)| self.arg(y)).collect();
        self.pass(how, args)
    }

    /// A call of `to`, which is called as `how`.
    pub(super) fn call_as(&mut self, how: &Convention, to: Target, args: &Passed) -> ir::Inst {
        match to {
            Target::Function(f) => self.b.ins().call(f, &args.0),
            Target::At(p) => {
                let sig = self.b.import_signature((*how.sig).clone());
                self.b.ins().call_indirect(sig, p, &args.0)
            }
        }
    }

    /// Gives this function, which is called as `how` and has no block yet, a signature with room for what the calls at the ends of `body` pass (spec 046 FR10).
    /// (By the `tail` convention there's room for any that's in registers.)
    pub(super) fn makes_room_for_jumps(
        &mut self,
        body: &FnBody,
        how: &Convention,
    ) -> Result<(), String> {
        let Some(passing) = Passing::of(self.jit.m_ref().isa()) else {
            return Ok(());
        };
        let inner = self.jit.inner.get(&self.self_id).map(|(_, bytes)| *bytes);
        if how.sig.call_conv == CallConv::Tail && inner.is_none() {
            return Ok(());
        }
        let own = Given::of(passing, &how.sig.params).with_bytes(inner.unwrap_or(0));
        let mut given = inner.map(|_| own);
        for call in calls_at_ends(body) {
            let to = match call {
                // (a turn of its loop)
                Expr::Fap(f, _) if intern(f) == self.self_id => continue,
                // (a constant is read)
                Expr::Fap(_, ys) if ys.is_empty() => continue,
                Expr::Fap(f, _) => match self.callee(f)? {
                    Callee::Direct { how, .. } => how,
                    _ => continue,
                },
                Expr::Ap(_, ys) => self.jit.runtime_convention(1 + ys.len()),
                _ => continue,
            };
            if to.to_jump_to && !to.array && to.sig.returns == how.sig.returns {
                let takes = Given::of(passing, &to.sig.params);
                given = given.unwrap_or(own).with(takes).or(given);
            }
        }
        if let Some(given) = given {
            self.b.func.signature = given.signature(&how.sig);
            self.given = Some(given);
        }
        Ok(())
    }

    /// The parameters of this function, which is called as `how`, one for each of that signature, out of those that it's compiled with
    /// ([`Translator::makes_room_for_jumps`]).
    pub(super) fn its_own(&mut self, how: &Convention, all: Vec<ir::Value>) -> Vec<ir::Value> {
        match self.given {
            Some(given) => given.taken_up(&mut self.b, &how.sig.params, &all),
            None => all,
        }
    }

    /// Whether a call of what's called as `how` can be a jump that ends this frame (spec 046 FR10): it gives what this function gives, and what it's given has
    /// room among what this function was given. (An array of arguments is in the frame that would end.)
    pub(super) fn jumps_to(&self, how: &Convention) -> bool {
        let own = &self.b.func.signature;
        if !how.to_jump_to || how.array || how.sig.returns != own.returns {
            return false;
        }
        match self.given {
            Some(given) => given.with(given.takes(&how.sig.params)) == Some(given),
            None => own.call_conv == CallConv::Tail && self.jit.tail_compatible(&how.sig),
        }
    }

    /// A call of `f`, which is called as `how`, as a jump that ends this frame ([`Translator::jumps_to`]).
    pub(super) fn jump_as(
        &mut self,
        how: &Convention,
        mut f: ir::FuncRef,
        args: &Passed,
    ) -> Result<(), String> {
        assert!(!how.array, "the arguments of a jump outlive the frame");
        let mut args = args.0.clone();
        let sig = match self.given {
            Some(given) => {
                args = given.laid_down(&mut self.b, &how.sig.params, &args);
                let sig = self.b.func.signature.clone();
                if let Some(crossed) = given.crossed(&how.sig.params) {
                    f = self.crossing(crossed, &sig, f)?;
                }
                sig
            }
            // (declared as C code: a jump has to have the convention of this function)
            None => ir::Signature {
                call_conv: self.b.func.signature.call_conv,
                ..(*how.sig).clone()
            },
        };
        let mut to = self.b.func.dfg.ext_funcs[f].clone();
        let f = match self.b.func.dfg.signatures[to.signature] == sig {
            true => f,
            false => {
                to.signature = self.b.import_signature(sig);
                self.b.func.import_function(to)
            }
        };
        self.b.ins().return_call(f, &args);
        Ok(())
    }

    /// A function with this one's signature that has the arguments of `f` where `f` looks for them, and jumps there ([`Crossed`]).
    fn crossing(
        &mut self,
        crossed: Crossed,
        sig: &ir::Signature,
        f: ir::FuncRef,
    ) -> Result<ir::FuncRef, String> {
        let ir::ExternalName::User(of) = self.b.func.dfg.ext_funcs[f].name else {
            return Err("a jump to a function without a number".into());
        };
        let to = &self.b.func.params.user_named_funcs()[of];
        let to = ModuleRelocTarget::user(to.namespace, to.index);
        let (code, at) = crossed.code(to, !self.jit.is_aot());
        let id = self.jit.define_by_hand(sig, &code, at);
        let id = id.map_err(|e| format!("a jump across registers: {e}"))?;
        Ok(self.func_ref(id))
    }

    /// The `n` arguments of a function that is called as `how`, whose entry block has the parameters `given`.
    pub(super) fn args_given(
        &mut self,
        how: &Convention,
        given: Vec<ir::Value>,
        n: usize,
    ) -> Vec<ir::Value> {
        if !how.array {
            return given;
        }
        let at = |i: usize| (8 * i) as i32;
        (0..n)
            .map(|i| self.b.ins().load(types::I64, NOTRAP, given[0], at(i)))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_env::Decls;
    use super::super::{Arc, FxMap, JitEnv};
    use super::*;
    use crate::types::{Decl, FnBody, Terminal};

    /// A function that returns its first argument.
    fn function(name: &str, params: Vec<Param>, ty: IrType) -> Decl {
        let body = FnBody {
            instrs: Vec::new(),
            term: Terminal::Ret(Arg::Var(1)),
        };
        Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty,
            body,
            info: Default::default(),
        }
    }

    fn params(types: &[(IrType, bool)]) -> Vec<Param> {
        let param = |(i, (ty, borrow)): (usize, &(IrType, bool))| Param {
            x: i as u32 + 1,
            borrow: *borrow,
            ty: ty.clone(),
        };
        types.iter().enumerate().map(param).collect()
    }

    fn jit(decls: Vec<Decl>) -> Jit {
        // (the runtime, which code that makes a closure calls)
        let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(stock))
            .expect("load libleanshared");
        let decls = decls.into_iter().map(|d| (d.name().clone(), Arc::new(d)));
        let env: Arc<dyn JitEnv> = Arc::new(Decls::new(decls.collect::<FxMap<_, _>>()));
        Jit::new(env.clone(), env).unwrap()
    }

    /// spec 046 FR17: only the boxed version of a function of more than 16 parameters takes an array of them, whoever
    /// compiled it, and no call of it is a jump: the array is in the frame that would end.
    #[test]
    fn a_boxed_version_of_more_than_sixteen_parameters_takes_an_array() {
        let jit = jit(Vec::new());
        for n in [1, 6, 7, 15, 16, 17, 33] {
            let ps = params(&vec![(IrType::Object, false); n]);
            let plain = jit.convention(&function("f", ps.clone(), IrType::Object), false);
            assert_eq!((plain.sig().params.len(), plain.array), (n, false));
            let boxed = jit.convention(&function("f._boxed", ps, IrType::Object), false);
            let passed = if n > 16 { 1 } else { n };
            assert_eq!((boxed.sig().params.len(), boxed.array), (passed, n > 16));
            assert_eq!(boxed.is_tail(), plain.is_tail(), "{n} parameters");
            let other = jit.boxed_convention(n);
            assert_eq!(
                (&other.sig().params, &other.sig().returns, other.array),
                (&boxed.sig().params, &boxed.sig().returns, boxed.array)
            );
        }
    }

    /// spec 046 FR17: C has no parameter for a `void` one, and none for an erased one of an extern that is a C function.
    #[test]
    fn a_c_function_has_no_erased_parameters() {
        let jit = jit(Vec::new());
        let types = [IrType::Erased, IrType::Object, IrType::Void, IrType::UInt8];
        let ps = params(&types.map(|t| (t, false)));
        let d = function("f", ps, IrType::Object);
        let count = |c_function| jit.convention(&d, c_function).sig().params.len();
        assert_eq!((count(false), count(true)), (3, 2));
    }

    /// spec 046 FR17: `lean_apply_<n>` passes objects, which it gives away, and takes one: a closure is made of no other
    /// code.
    #[test]
    fn a_closure_is_only_made_of_a_closures_code() {
        let object = (IrType::Object, false);
        let cases = [
            (object.clone(), IrType::Object, true),
            ((IrType::Erased, false), IrType::Object, true),
            ((IrType::Object, true), IrType::Object, false),
            ((IrType::UInt64, false), IrType::Object, false),
            ((IrType::Void, false), IrType::Object, false),
            (object.clone(), IrType::UInt8, false),
        ];
        for (param, ty, fine) in cases {
            let f = function("f", params(&[param.clone(), object.clone()]), ty.clone());
            let how = jit(Vec::new()).convention(&f, false);
            assert_eq!(how.is_a_closures(&f), fine, "{param:?} -> {ty:?}");
        }
    }
}
