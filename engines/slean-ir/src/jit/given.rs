//! What a function is given as it's called (spec 046 FR10): the registers, and the bytes of the stack, that C's compilers pass arguments in.
//!
//! A call in tail position can be a jump where all that the callee is given has a place among what this function was given: a register, which a
//! function may use up as it likes, or a byte of the stack that its own caller laid down for it. (What's behind the last of these is the caller's.) That's the rule of C's compilers. In C's
//! convention Cranelift jumps only from a function to one of the very same signature. So a function that ends with calls is compiled with a signature
//! that has, beside its own parameters, the registers that these calls fill. Whoever calls it knows nothing of them and leaves them as they are,
//! and it never reads them.
//!
//! On Windows the k-th argument has the k-th register for integers or the k-th for floats. A signature has one kind for each number. Where the callee's is another one than this
//! function's, the argument goes in this one's register, and a few instructions before the callee's move it over ([`Crossed`]).

use cranelift_codegen::binemit::Reloc;
use cranelift_codegen::ir::{self, AbiParam, InstBuilder as _, MemFlagsData, types};
use cranelift_codegen::isa::{CallConv, TargetIsa};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId, Module, ModuleReloc, ModuleRelocTarget, ModuleResult};

/// How a platform's C compilers pass arguments of the kinds that Lean has, integers and floats of at most eight bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Passing {
    /// C's convention there.
    convention: CallConv,
    /// How many registers there are for integers, and how many for floats.
    ints: usize,
    floats: usize,
    /// Whether an argument has the register of its number, of whichever kind it is (Windows).
    by_number: bool,
    /// Whether an argument on the stack takes no more than its own size, and not a word (macOS on ARM64).
    packed: bool,
}

/// Where an argument is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Place {
    Int(usize),
    Float(usize),
    /// So many bytes behind the first one on the stack.
    Stack(usize),
}

impl Passing {
    /// `None`: nobody has looked at how it's done there.
    pub(super) fn of(isa: &dyn TargetIsa) -> Option<Passing> {
        Passing::by(isa.name(), isa.default_call_conv())
    }

    fn by(architecture: &str, convention: CallConv) -> Option<Passing> {
        let (registers, by_number, packed) = match (architecture, convention) {
            ("x64", CallConv::SystemV) => ((6, 8), false, false),
            ("x64", CallConv::WindowsFastcall) => ((4, 4), true, false),
            ("aarch64", CallConv::SystemV) => ((8, 8), false, false),
            ("aarch64", CallConv::AppleAarch64) => ((8, 8), false, true),
            _ => return None,
        };
        Some(Passing {
            convention,
            ints: registers.0,
            floats: registers.1,
            by_number,
            packed,
        })
    }

    /// How many bytes of the stack an argument for `p` takes that's there.
    fn takes(self, p: &AbiParam) -> usize {
        match self.packed {
            true => p.value_type.bytes() as usize,
            false => 8,
        }
    }

    /// Where the arguments for `params` are.
    pub(super) fn places(self, params: &[AbiParam]) -> Vec<Place> {
        let (mut ints, mut floats, mut stack) = (0, 0, 0);
        let place = |(number, p): (usize, &AbiParam)| {
            let is_float = p.value_type.is_float();
            let (next, of) = match is_float {
                true => (&mut floats, self.floats),
                false => (&mut ints, self.ints),
            };
            let register = if self.by_number { number } else { *next };
            *next += 1;
            if register < of {
                return match is_float {
                    true => Place::Float(register),
                    false => Place::Int(register),
                };
            }
            let takes = self.takes(p);
            let at = usize::next_multiple_of(stack, takes);
            stack = at + takes;
            Place::Stack(at)
        };
        params.iter().enumerate().map(place).collect()
    }
}

/// The registers and the bytes of the stack that arguments are in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Given {
    passing: Passing,
    /// A bit for each register.
    ints: u32,
    floats: u32,
    /// How many of the stack. Each argument there takes a whole word, but not where they're packed.
    bytes: usize,
}

impl Given {
    pub(super) fn of(passing: Passing, params: &[AbiParam]) -> Given {
        let mut given = Given {
            passing,
            ints: 0,
            floats: 0,
            bytes: 0,
        };
        for (place, p) in passing.places(params).into_iter().zip(params) {
            match place {
                Place::Int(k) => given.ints |= 1 << k,
                Place::Float(k) => given.floats |= 1 << k,
                Place::Stack(at) => given.bytes = at + passing.takes(p),
            }
        }
        given
    }

    /// What the arguments for `params` take.
    pub(super) fn takes(self, params: &[AbiParam]) -> Given {
        Given::of(self.passing, params)
    }

    /// This one with the registers of `other`, too. `None` where a jump can't lay all of `other` down: it takes more of the stack than there is.
    pub(super) fn with(self, other: Given) -> Option<Given> {
        // (by their numbers: what's an integer's here stays one)
        let taken = |by: u32| if self.passing.by_number { by } else { 0 };
        (other.bytes <= self.bytes).then_some(Given {
            ints: self.ints | other.ints & !taken(self.floats),
            floats: self.floats | other.floats & !taken(self.ints),
            ..self
        })
    }

    /// This one with so many bytes of the stack at least.
    pub(super) fn with_bytes(self, bytes: usize) -> Given {
        Given {
            bytes: self.bytes.max(bytes),
            ..self
        }
    }

    pub(super) fn bytes(self) -> usize {
        self.bytes
    }

    /// Which of the arguments for `params` are in a register of the other kind than whoever takes them looks at, if any is.
    pub(super) fn crossed(self, params: &[AbiParam]) -> Option<Crossed> {
        let to = self.takes(params);
        let crossed = Crossed {
            to_ints: to.ints & self.floats,
            to_floats: to.floats & self.ints,
        };
        let is_any = self.passing.by_number && (crossed.to_ints | crossed.to_floats) != 0;
        is_any.then_some(crossed)
    }

    /// The signature in C's convention that has all of it and gives what `own` does: a parameter for each register in turn, then those for the stack.
    pub(super) fn signature(self, own: &ir::Signature) -> ir::Signature {
        ir::Signature {
            params: self.kinds().into_iter().map(AbiParam::new).collect(),
            returns: own.returns.clone(),
            call_conv: self.passing.convention,
        }
    }

    /// The types of its parameters.
    fn kinds(self) -> Vec<ir::Type> {
        let (ints, floats) = self.registers();
        let is_float = |k: usize| match self.passing.by_number {
            true => self.floats >> k & 1 != 0,
            false => k >= ints,
        };
        let registers = if self.passing.by_number {
            ints
        } else {
            ints + floats
        };
        let kind = |k| if is_float(k) { types::F64 } else { types::I64 };
        let on_the_stack = self.pieces().into_iter().map(|(_, ty)| ty);
        (0..registers).map(kind).chain(on_the_stack).collect()
    }

    /// What of the stack each parameter has that's there, and from which byte on: a word as often as there's one, and of what's left 4 bytes, 2 and 1. (So no argument lies
    /// across two of them: each is at a multiple of its size.)
    fn pieces(self) -> Vec<(usize, ir::Type)> {
        let words = (0..self.bytes / 8).map(|k| (8 * k, types::I64));
        let small = [types::I32, types::I16, types::I8].into_iter();
        let rest = small.filter_map(|ty| {
            let size = ty.bytes() as usize;
            (self.bytes & size != 0).then_some((self.bytes & !(2 * size - 1), ty))
        });
        words.chain(rest).collect()
    }

    /// The parameter of [`Given::signature`] that has `place`, and how many bits of it come before that.
    pub(super) fn parameter(self, place: Place) -> (usize, usize) {
        let (ints, floats) = self.registers();
        let by_number = self.passing.by_number;
        match place {
            Place::Int(k) => (k, 0),
            Place::Float(k) => (if by_number { k } else { ints + k }, 0),
            Place::Stack(at) => {
                let registers = if by_number { ints } else { ints + floats };
                let pieces = self.pieces();
                let k = pieces.partition_point(|(from, _)| *from <= at) - 1;
                (registers + k, 8 * (at - pieces[k].0))
            }
        }
    }

    /// How many registers of each kind the signature has; by their numbers, how many in all.
    fn registers(self) -> (usize, usize) {
        let up_to_the_last = |bits: u32| (u32::BITS - bits.leading_zeros()) as usize;
        let ints = match self.passing.by_number {
            true => up_to_the_last(self.ints | self.floats),
            false => up_to_the_last(self.ints),
        };
        // (nothing is on the stack before the registers for integers are used up)
        let ints = if self.bytes > 0 {
            self.passing.ints
        } else {
            ints
        };
        (ints, up_to_the_last(self.floats))
    }

    /// The arguments for `params`, taken out of all that a function of [`Given::signature`] is given.
    pub(super) fn taken_up(
        self,
        b: &mut FunctionBuilder<'_>,
        params: &[AbiParam],
        all: &[ir::Value],
    ) -> Vec<ir::Value> {
        let its = |(place, p): (Place, &AbiParam)| {
            let (k, before) = self.parameter(place);
            if b.func.dfg.value_type(all[k]) == p.value_type {
                return all[k];
            }
            let bits = as_bits(b, all[k]);
            let bits = match before {
                0 => bits,
                n => b.ins().ushr_imm_u(bits, n as i64),
            };
            of_bits(b, bits, p.value_type)
        };
        let places = self.passing.places(params);
        places.into_iter().zip(params).map(its).collect()
    }

    /// The arguments `args` for `params` as those of a function of [`Given::signature`]: each where a function with these parameters looks for it, and 0 where it
    /// doesn't look.
    pub(super) fn laid_down(
        self,
        b: &mut FunctionBuilder<'_>,
        params: &[AbiParam],
        args: &[ir::Value],
    ) -> Vec<ir::Value> {
        let types = self.kinds();
        // each as it is, or its bits in a word, with those of others that share one parameter with it
        let mut whole: Vec<Option<ir::Value>> = vec![None; types.len()];
        let mut shared = whole.clone();
        for (place, v) in self.passing.places(params).into_iter().zip(args) {
            let (k, before) = self.parameter(place);
            if b.func.dfg.value_type(*v) == types[k] {
                whole[k] = Some(*v);
                continue;
            }
            let bits = as_bits(b, *v);
            let bits = match before {
                0 => bits,
                n => b.ins().ishl_imm_u(bits, n as i64),
            };
            shared[k] = Some(match shared[k] {
                Some(others) => b.ins().bor(others, bits),
                None => bits,
            });
        }
        let or_0 = |((whole, bits), ty): ((Option<_>, Option<_>), ir::Type)| match (whole, bits) {
            (Some(v), _) => v,
            (_, Some(bits)) => of_bits(b, bits, ty),
            _ if ty.is_float() => b.ins().f64const(0.0),
            _ => b.ins().iconst(ty, 0),
        };
        (whole.into_iter().zip(shared).zip(types))
            .map(or_0)
            .collect()
    }
}

/// The numbers of the registers whose arguments go over to those of the other kind, before a function of Windows' convention looks at them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Crossed {
    to_ints: u32,
    to_floats: u32,
}

impl Crossed {
    /// `movq` for each: `xmm0` to `xmm3`, and `rcx`, `rdx`, `r8` and `r9`.
    fn moves(self) -> Vec<u8> {
        const INTS: [(u8, u8); 4] = [(0x48, 1), (0x48, 2), (0x49, 0), (0x49, 1)];
        let mut code = Vec::new();
        for (k, (rex, int)) in INTS.into_iter().enumerate() {
            let both = 0xc0 | (k as u8) << 3 | int;
            for (these, op) in [(self.to_floats, 0x6e), (self.to_ints, 0x7e)] {
                if these >> k & 1 != 0 {
                    code.extend([0x66, rex, 0x0f, op, both]);
                }
            }
        }
        code
    }

    /// A function of `module`'s that moves them and jumps to `to`. It has nothing on the stack, so whoever unwinds needs nothing said of it. `far`: `to` can be
    /// anywhere (code compiled just in time).
    pub(super) fn before(
        self,
        module: &mut dyn Module,
        sig: &ir::Signature,
        to: ModuleRelocTarget,
        far: bool,
    ) -> ModuleResult<FuncId> {
        let mut code = self.moves();
        let (kind, addend) = match far {
            // movabs rax, to; jmp rax
            true => {
                code.extend([0x48, 0xb8]);
                (Reloc::Abs8, 0)
            }
            // jmp to
            false => {
                code.push(0xe9);
                (Reloc::X86CallPCRel4, -4)
            }
        };
        let at = ModuleReloc {
            offset: code.len() as u32,
            kind,
            name: to,
            addend,
        };
        match far {
            true => code.extend([0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xe0]),
            false => code.extend([0; 4]),
        }
        let id = module.declare_anonymous_function(sig)?;
        module.define_function_bytes(id, 16, &code, &[at])?;
        Ok(id)
    }
}

/// The bits of `v` in a word, 0 above them.
pub(super) fn as_bits(b: &mut FunctionBuilder<'_>, v: ir::Value) -> ir::Value {
    match b.func.dfg.value_type(v) {
        types::I64 => v,
        types::I8 | types::I16 | types::I32 => b.ins().uextend(types::I64, v),
        types::F64 => b.ins().bitcast(types::I64, MemFlagsData::new(), v),
        types::F32 => {
            let i = b.ins().bitcast(types::I32, MemFlagsData::new(), v);
            b.ins().uextend(types::I64, i)
        }
        ty => unreachable!("type {ty}"),
    }
}

/// What the lower bits of the word `v` are as a value of type `ty`.
pub(super) fn of_bits(b: &mut FunctionBuilder<'_>, v: ir::Value, ty: ir::Type) -> ir::Value {
    match ty {
        types::I64 => v,
        types::I8 | types::I16 | types::I32 => b.ins().ireduce(ty, v),
        types::F64 => b.ins().bitcast(types::F64, MemFlagsData::new(), v),
        types::F32 => {
            let i = b.ins().ireduce(types::I32, v);
            b.ins().bitcast(types::F32, MemFlagsData::new(), i)
        }
        ty => unreachable!("type {ty}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::{Signature, UserFuncName};
    use cranelift_frontend::FunctionBuilderContext;
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::{Linkage, default_libcall_names};
    use slean_base::random::Random;

    const KINDS: [ir::Type; 6] = [
        types::I8,
        types::I16,
        types::I32,
        types::I64,
        types::F32,
        types::F64,
    ];

    /// So many parameters at most, mostly words now and then, as Lean's functions have them.
    fn params(random: &mut Random, most: usize) -> Vec<AbiParam> {
        let words = random.chance(1, 2);
        let kind = |random: &mut Random| match words && random.chance(3, 4) {
            true => types::I64,
            false => *random.pick(&KINDS),
        };
        (0..random.below(most + 1))
            .map(|_| match kind(random) {
                ty @ (types::I8 | types::I16) => AbiParam::new(ty).uext(),
                ty => AbiParam::new(ty),
            })
            .collect()
    }

    /// What two functions that jump to each other see: how many more turns there are, and what each was given last.
    #[repr(C)]
    #[derive(Default)]
    struct Seen {
        turns: u64,
        given: [[u64; 24]; 2],
    }

    /// The bits that the parameter `k` gets from the bits `of`, those of one that the function before had.
    fn next_bits(k: usize, of: u64) -> u64 {
        of ^ (k as u64 + 1).wrapping_mul(0x0123_4567_89ab_cdef)
    }

    fn bits(ty: ir::Type, all: u64) -> u64 {
        all & u64::MAX >> (64 - ty.bits())
    }

    /// The function `me` of two, which has `params[me]`: it writes down what it was given, and, as long as there are turns, jumps to the other one, if it can, with
    /// numbers made of its own; else it gives 7.
    fn define(
        module: &mut JITModule,
        ids: [FuncId; 2],
        me: usize,
        sigs: &[Signature; 2],
        given: Option<Given>,
        seen: *const Seen,
        case: usize,
    ) {
        let target = module.isa().frontend_config();
        let mut ctx = module.make_context();
        let mut fctx = FunctionBuilderContext::new();
        ctx.func.signature = given.map_or(sigs[me].clone(), |g| g.signature(&sigs[me]));
        ctx.func.name = UserFuncName::user(0, ids[me].as_u32());
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let all = b.block_params(entry).to_vec();
        let own = given.map_or(all.clone(), |g| g.taken_up(&mut b, &sigs[me].params, &all));
        let seen = b.ins().iconst(types::I64, seen as i64);
        let mut words = Vec::new();
        for (k, v) in own.iter().enumerate() {
            let w = as_bits(&mut b, *v);
            let at = 8 + 8 * (24 * me + k) as i32;
            b.ins().store(MemFlagsData::trusted(), w, seen, at);
            words.push(w);
        }
        let turns = b.ins().load(types::I64, MemFlagsData::trusted(), seen, 0);
        let [goes_on, ends] = [(); 2].map(|()| b.create_block());
        b.ins().brif(turns, goes_on, &[], ends, &[]);
        b.switch_to_block(ends);
        let seven = b.ins().iconst(types::I64, 7);
        b.ins().return_(&[seven]);
        b.switch_to_block(goes_on);
        let to = &sigs[1 - me];
        match given.filter(|g| g.with(g.takes(&to.params)) == Some(*g)) {
            Some(given) => {
                let less = b.ins().iadd_imm_s(turns, -1);
                b.ins().store(MemFlagsData::trusted(), less, seen, 0);
                let args: Vec<ir::Value> = (to.params.iter().enumerate())
                    .map(|(k, p)| {
                        let of = match words.is_empty() {
                            true => turns,
                            false => words[k % words.len()],
                        };
                        let mix = b.ins().iconst(types::I64, next_bits(k, 0) as i64);
                        let w = b.ins().bxor(of, mix);
                        of_bits(&mut b, w, p.value_type)
                    })
                    .collect();
                let args = given.laid_down(&mut b, &to.params, &args);
                let mut id = ids[1 - me];
                if let Some(crossed) = given.crossed(&to.params) {
                    let to = ModuleRelocTarget::user(0, id.as_u32());
                    id = (crossed.before(module, &b.func.signature, to, case % 4 < 2)).unwrap();
                }
                let to = module.declare_func_in_func(id, b.func);
                let mut to = b.func.dfg.ext_funcs[to].clone();
                to.signature = b.import_signature(b.func.signature.clone());
                let to = b.func.import_function(to);
                b.ins().return_call(to, &args);
            }
            None => {
                let seven = b.ins().iconst(types::I64, 7);
                b.ins().return_(&[seven]);
            }
        }
        b.seal_all_blocks();
        b.finalize(target);
        module
            .define_function(ids[me], &mut ctx)
            .expect("it's compiled");
    }

    /// A C function that takes the first one's arguments out of a list, calls it as others do, who know nothing of what more it's compiled with, and gives what it
    /// gives and what each of the numbers held in the meantime is then.
    fn define_caller(module: &mut JITModule, to: FuncId, sig: &Signature) -> FuncId {
        let target = module.isa().frontend_config();
        let mut ctx = module.make_context();
        let mut fctx = FunctionBuilderContext::new();
        ctx.func.signature = module.make_signature();
        ctx.func.signature.params.push(AbiParam::new(types::I64));
        ctx.func.signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_function("calls", Linkage::Local, &ctx.func.signature)
            .unwrap();
        ctx.func.name = UserFuncName::user(0, id.as_u32());
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let list = b.block_params(entry)[0];
        let load = |b: &mut FunctionBuilder<'_>, ty, k: usize| {
            b.ins()
                .load(ty, MemFlagsData::trusted(), list, 8 * k as i32)
        };
        let held: Vec<ir::Value> = (0..24).map(|k| load(&mut b, types::I64, k)).collect();
        let floats: Vec<ir::Value> = (0..12).map(|k| load(&mut b, types::F64, k)).collect();
        let args: Vec<ir::Value> = (sig.params.iter().enumerate())
            .map(|(k, p)| of_bits(&mut b, held[k], p.value_type))
            .collect();
        let to = module.declare_func_in_func(to, b.func);
        let call = b.ins().call(to, &args);
        let mut sum = b.inst_results(call)[0];
        for (k, v) in held.iter().chain(&floats).enumerate() {
            let w = as_bits(&mut b, *v);
            let w = b.ins().rotl_imm_u(w, k as i64);
            sum = b.ins().iadd(sum, w);
        }
        b.ins().return_(&[sum]);
        b.seal_all_blocks();
        b.finalize(target);
        module.define_function(id, &mut ctx).expect("it's compiled");
        id
    }

    /// spec 046 FR10: two functions of any signatures jump to each other where C's compilers would, by each convention of this architecture: each finds its arguments
    /// where it looks for them, whoever called the first one finds the stack and the registers as they were, and a hundred thousand turns take no more of the stack than one.
    #[test]
    fn functions_of_any_signatures_jump_to_each_other() {
        let conventions = match std::env::consts::ARCH {
            "x86_64" => [CallConv::SystemV, CallConv::WindowsFastcall],
            _ => [CallConv::SystemV, CallConv::AppleAarch64],
        };
        let mut random = Random::new(46);
        let mut jumped = [[0; 3]; 2];
        for case in 0..600 {
            let which = case % 2;
            let isa = super::super::host_isa(false).unwrap();
            let passing = Passing::by(isa.name(), conventions[which]).expect("one of the two");
            let mut module = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
            let most = *random.pick(&[4, 9, 20]);
            let sigs = [(); 2].map(|()| {
                let mut sig = Signature::new(conventions[which]);
                sig.params = params(&mut random, most);
                sig.returns.push(AbiParam::new(types::I64));
                sig
            });
            let its = [0, 1].map(|me: usize| {
                let own = Given::of(passing, &sigs[me].params);
                own.with(own.takes(&sigs[1 - me].params))
            });
            let ids = ["one", "other"].map(|n| {
                let sig = &sigs[usize::from(n == "other")];
                module.declare_function(n, Linkage::Local, sig).unwrap()
            });
            let mut seen = Box::new(Seen::default());
            for me in 0..2 {
                define(&mut module, ids, me, &sigs, its[me], &raw const *seen, case);
            }
            let calls = define_caller(&mut module, ids[0], &sigs[0]);
            module.finalize_definitions().unwrap();
            let there = its.iter().take_while(|g| g.is_some()).count();
            jumped[which][there] += 1;
            seen.turns = [0, 1, 100_000][there];
            let turns = seen.turns;
            let list: [u64; 24] = std::array::from_fn(|_| random.bits());
            let code = module.get_finalized_function(calls) as usize;
            let gave = slean_base::sync::scope(|s| {
                let run = move || {
                    // SAFETY: `define_caller` made it, of this signature; the module and `seen` stay until it's back.
                    let calls: extern "C" fn(*const u64) -> u64 =
                        unsafe { std::mem::transmute(code) };
                    calls(list.as_ptr())
                };
                let thread = slean_base::thread::Builder::new().stack_size(256 << 10);
                thread.spawn_scoped(s, run).unwrap().join().unwrap()
            });
            let held = (list.iter().chain(&list[..12])).enumerate();
            let want = held.fold(7u64, |sum, (k, w)| {
                sum.wrapping_add(w.rotate_left(k as u32))
            });
            assert_eq!(gave, want, "case {case}: {sigs:?}");
            // what each was given last
            let mut last = list[..sigs[0].params.len()].to_vec();
            let cut = |me: usize, last: &mut Vec<u64>| {
                for (w, p) in last.iter_mut().zip(&sigs[me].params) {
                    *w = bits(p.value_type, *w);
                }
            };
            cut(0, &mut last);
            let mut want = [last.clone(), Vec::new()];
            for turn in 0..turns {
                let me = (turn % 2) as usize;
                let from = last;
                last = (0..sigs[1 - me].params.len())
                    .map(|k| {
                        let of = from.get(k % from.len().max(1));
                        next_bits(k, of.copied().unwrap_or(turns - turn))
                    })
                    .collect();
                cut(1 - me, &mut last);
                want[1 - me] = last.clone();
            }
            // SAFETY: nobody runs the module's code any more.
            let seen = unsafe { std::ptr::read_volatile(&raw const *seen) };
            assert_eq!(seen.turns, 0, "case {case}");
            for me in 0..2 {
                assert_eq!(
                    seen.given[me][..want[me].len()],
                    want[me],
                    "case {case}, {me}: {sigs:?}"
                );
            }
            // SAFETY: as above.
            unsafe { module.free_memory() };
        }
        // (both ways, one way, none)
        assert!(jumped.iter().flatten().all(|n| *n > 20), "{jumped:?}");
    }

    /// spec 046 FR10: a function that jumps writes nothing on the stack that isn't its own: what it's compiled to be given ends where its own arguments do, and what's behind is its
    /// caller's. Each argument is where it's looked for, in one parameter alone.
    #[test]
    fn what_a_function_is_given_ends_where_its_own_arguments_do() {
        let mut random = Random::new(1);
        let conventions = [
            ("x64", CallConv::SystemV),
            ("x64", CallConv::WindowsFastcall),
            ("aarch64", CallConv::SystemV),
            ("aarch64", CallConv::AppleAarch64),
        ];
        let (mut jump, mut are_packed) = ([0; 4], 0);
        for case in 0..100_000 {
            let (architecture, convention) = conventions[case % 4];
            let passing = Passing::by(architecture, convention).expect("one of the four");
            let ends = |params: &[AbiParam]| {
                let places = passing.places(params).into_iter().zip(params);
                let end = |(place, p)| match place {
                    Place::Stack(at) => at + passing.takes(p),
                    _ => 0,
                };
                places.map(end).max().unwrap_or(0)
            };
            let [own, to] = [(); 2].map(|()| params(&mut random, 24));
            let given = Given::of(passing, &own);
            let Some(given) = given.with(given.takes(&to)) else {
                assert!(ends(&to) > ends(&own));
                continue;
            };
            jump[case % 4] += 1;
            let mut sig = Signature::new(convention);
            sig.returns.push(AbiParam::new(types::I64));
            let sig = given.signature(&sig);
            assert_eq!(ends(&sig.params), ends(&own), "{own:?} {to:?}");
            assert!(ends(&to) <= ends(&own));
            are_packed += usize::from(ends(&own) % 8 != 0);
            let there = passing.places(&sig.params);
            for params in [&own, &to] {
                for (place, p) in passing.places(params).into_iter().zip(params) {
                    let (k, before) = given.parameter(place);
                    let size = sig.params[k].value_type.bits() as usize;
                    assert!(before + p.value_type.bits() as usize <= size);
                    let is_there = match (place, there[k]) {
                        (Place::Stack(at), Place::Stack(from)) => at == from + before / 8,
                        (place, register) => place == register || passing.by_number,
                    };
                    assert!(is_there, "{place:?} of {params:?} in {sig:?}");
                }
            }
        }
        assert!(jump.iter().all(|n| *n > 10_000) && are_packed > 1_000);
    }

    /// spec 046 FR10: there's room for a call's arguments where C's compilers have it: any registers, but no more of the stack than the caller was given.
    #[test]
    fn a_jump_has_the_room_that_c_has() {
        let int = AbiParam::new(types::I64);
        let float = AbiParam::new(types::F64);
        let small = AbiParam::new(types::I8).uext();
        let fits = |passing: Passing, own: &[AbiParam], to: &[AbiParam]| {
            let own = Given::of(passing, own);
            own.with(own.takes(to)).is_some()
        };
        let linux = Passing::by("x64", CallConv::SystemV).unwrap();
        let windows = Passing::by("x64", CallConv::WindowsFastcall).unwrap();
        let mac = Passing::by("aarch64", CallConv::AppleAarch64).unwrap();
        // registers, however few are its own
        assert!(fits(linux, &[], &[int; 6]) && !fits(linux, &[], &[int; 7]));
        assert!(fits(windows, &[], &[int; 4]) && !fits(windows, &[], &[int; 5]));
        assert!(fits(mac, &[], &[int; 8]) && !fits(mac, &[], &[int; 9]));
        assert!(fits(linux, &[int; 6], &[float; 8]));
        // the stack
        assert!(fits(linux, &[int; 8], &[int; 8]) && !fits(linux, &[int; 8], &[int; 9]));
        assert!(fits(linux, &[small; 8], &[int; 8]));
        assert!(fits(windows, &[int; 6], &[float; 6].map(|_| int)));
        // (on macOS sixteen small ones are eight registers and one word, and fifteen a byte less)
        assert!(fits(mac, &[small; 16], &[int; 9]) && !fits(mac, &[small; 16], &[int; 10]));
        assert!(!fits(mac, &[small; 15], &[int; 9]) && fits(mac, &[int; 9], &[small; 16]));
        // on Windows a register's number is an integer's or a float's
        for (to, crossed) in [
            (&[int, float, float][..], None),
            (&[float, float], Some((0, 1))),
            (&[float, int], Some((2, 1))),
            (&[int, int, int, float], Some((2, 0))),
        ] {
            assert!(fits(windows, &[int, float], to) && fits(linux, &[int, float], to));
            let own = Given::of(windows, &[int, float]);
            let own = own.with(own.takes(to)).unwrap();
            let crossed = crossed.map(|(to_ints, to_floats)| Crossed { to_ints, to_floats });
            assert_eq!(own.crossed(to), crossed);
        }
        assert_eq!(Passing::by("riscv64", CallConv::SystemV), None);
        // (whoever has an inner entry has room for the widest of its circle)
        let own = Given::of(linux, &[int]);
        assert!(own.with(own.takes(&[int; 9])).is_none());
        assert!(own.with_bytes(24).with(own.takes(&[int; 9])).is_some());
    }
}
