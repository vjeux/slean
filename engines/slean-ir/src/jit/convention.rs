//! How compiled code is called (spec 046 FR17).
//!
//! A function takes the parameters that C has of it one by one. One kind doesn't: the boxed version of a function of
//! more than 16 parameters, which is the code of its closures, takes a pointer to all of them (`lean_object**`), as
//! Lean's C backend compiles it and `lean_apply_<n>` calls it.
//!
//! [`Convention`] says how a function is called, and only this file looks at what decides it. Whoever defines a
//! function, calls one or makes a closure of one has it from here. A call takes its arguments as [`Passed`], which only
//! this file makes, so none can be written that forgets the array.

use super::{Jit, NOTRAP, Translator, abi_param};
use crate::abi;
use crate::name::Name;
use crate::types::{Arg, Callable, IrType, Param};
use cranelift_codegen::ir::{self, AbiParam, InstBuilder as _, types};
use cranelift_codegen::isa::CallConv;
use std::rc::Rc;

/// How a function is called.
#[derive(Clone)]
pub(super) struct Convention {
    sig: Rc<ir::Signature>,
    /// Whether it's a C function that an extern names, which doesn't have the extern's erased parameters.
    c_function: bool,
    /// Whether its arguments are an array, whose address `sig` has.
    array: bool,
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

impl Convention {
    /// The convention of the code that computes a constant, of signature `sig`, which has no parameters.
    pub(super) fn of_constant(sig: ir::Signature) -> Convention {
        assert!(sig.params.is_empty(), "a constant with parameters");
        Convention {
            sig: Rc::new(sig),
            c_function: false,
            array: false,
        }
    }

    pub(super) fn sig(&self) -> &ir::Signature {
        &self.sig
    }

    /// Whether the code has the parameter `p` of the function's declaration.
    pub(super) fn has(&self, p: &Param) -> bool {
        !matches!(p.ty, IrType::Void) && !(self.c_function && matches!(p.ty, IrType::Erased))
    }

    /// The convention of a package's C function that is called like this: where a jump to it is as good as one to a function of
    /// ours, as [`Jit::runtime_convention`] says of the runtime's, it's one to jump to.
    pub(super) fn jumped_to(mut self, jit: &Jit) -> Convention {
        if jit.tail_compatible(&self.sig) {
            Rc::make_mut(&mut self.sig).call_conv = CallConv::Tail;
        }
        self
    }

    /// The convention of its internal entry, which returns a constructor's number and `leaves` fields in registers
    /// (spec 046 FR3).
    pub(super) fn returning(mut self, leaves: usize) -> Convention {
        let sig = Rc::make_mut(&mut self.sig);
        sig.call_conv = CallConv::Tail;
        sig.returns = vec![AbiParam::new(types::I64); 1 + leaves];
        self
    }

    /// Whether a call of it can be a jump that ends the caller's frame (spec 046 FR10): it has the `tail` calling
    /// convention, and its arguments are in registers, not in an array of that frame.
    pub(super) fn jumps(&self) -> bool {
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
        }
    }

    /// How a function of the runtime that takes `n` objects and gives one is called: C code, but where `tail` is C's own
    /// convention ([`Jit::tail_compatible`]) a jump to it is as good as one to ours.
    pub(super) fn runtime_convention(&self, n: usize) -> Convention {
        let mut sig = self.m_ref().make_signature();
        sig.params = vec![AbiParam::new(types::I64); n];
        sig.returns.push(AbiParam::new(types::I64));
        if self.tail_compatible(&sig) {
            sig.call_conv = CallConv::Tail;
        }
        Convention {
            sig: Rc::new(sig),
            c_function: false,
            array: false,
        }
    }

    /// spec 046 FR10: whether a compiled Lean function of signature `s` takes Cranelift's `tail`
    /// calling convention, the one whose calls in tail position are jumps (`return_call`): on
    /// x86-64 with the System V convention, when every argument of `s` is passed in a register (at
    /// most six integers and eight floats) and it returns one value. There `tail` passes the
    /// arguments, returns the value and preserves the registers exactly as System V does, so that
    /// C and Rust code, closures and the interpreter call these functions as before
    /// (`tail_conv_is_system_v_for_register_arguments` holds it).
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

    /// A call of `f`, which is called as `how`, as a jump that ends this frame ([`Convention::jumps`]).
    pub(super) fn jump_as(&mut self, how: &Convention, f: ir::FuncRef, args: &Passed) {
        assert!(how.jumps(), "the arguments of a jump outlive the frame");
        // (declared as C code: a jump has to have the convention of this function)
        let mut to = self.b.func.dfg.ext_funcs[f].clone();
        let f = match self.b.func.dfg.signatures[to.signature] == *how.sig {
            true => f,
            false => {
                to.signature = self.b.import_signature((*how.sig).clone());
                self.b.func.import_function(to)
            }
        };
        self.b.ins().return_call(f, &args.0);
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
            assert_eq!(boxed.jumps(), plain.jumps(), "{n} parameters");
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
