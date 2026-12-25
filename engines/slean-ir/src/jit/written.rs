//! spec 015 FR110: the instructions that run in place of `lean.h`'s functions on words, written out in Lean as the code generator gives
//! them to Cranelift. `proofs/MachineCode.lean` has them between two lines, and proves of each that it gives what Lean's definition does.

use std::fmt::Write as _;

use cranelift_codegen::ir::{self, AbiParam, InstBuilder as _, InstructionData as I, Opcode as O};
use cranelift_module::Linkage;

use super::ops::{self, Args, Known};
use super::{Jit, aot, test_env};
use crate::abi;
use crate::c_fn::{CFn, NatOp, Word, WordOp};
use crate::name::Name;

/// The arguments and the result of `f` in C, where they are words. A natural number or an integer is one, too: its object's address, or
/// a small number with its tag.
fn signature(f: CFn) -> Option<(Vec<ir::Type>, ir::Type)> {
    use ir::types::{I8, I64};
    let ty = ops::word;
    Some(match f {
        CFn::Word(w, op) => match op {
            WordOp::Add | WordOp::Sub | WordOp::Mul | WordOp::Div | WordOp::Mod => {
                (vec![ty(w); 2], ty(w))
            }
            WordOp::Land | WordOp::Lor | WordOp::Xor | WordOp::Shl | WordOp::Shr => {
                (vec![ty(w); 2], ty(w))
            }
            WordOp::Complement | WordOp::Neg | WordOp::Abs | WordOp::Log2 => (vec![ty(w)], ty(w)),
            WordOp::DecEq | WordOp::DecLt | WordOp::DecLe => (vec![ty(w); 2], I8),
            WordOp::OfNat | WordOp::OfInt => (vec![I64], ty(w)),
            WordOp::ToNat | WordOp::ToInt => (vec![ty(w)], I64),
        },
        CFn::Convert(from, to) => (vec![ty(from)], ty(to)),
        CFn::OfBool(w) => (vec![I8], ty(w)),
        CFn::MixHash => (vec![I64; 2], I64),
        CFn::Nat(NatOp::Sub) => (vec![I64; 2], I64),
        CFn::Float(..) | CFn::Math(..) | CFn::Nat(_) | CFn::Int(_) => return None,
        CFn::Array(_) | CFn::Scalars(_) | CFn::String(_) => return None,
    })
}

/// The literal that a second operand is ([`function`]), one that no code has by itself.
const LITERAL: i64 = 0x5a;

/// What the code around an operation has told of its operand, where that makes a difference to the instructions.
#[derive(Clone, Copy, PartialEq)]
enum Told {
    Nothing,
    /// The last one is a literal, and no parameter.
    Literal,
    /// Its top bit is clear, as it's a mask of the parameter.
    Masked,
    /// It's the box of a number, the parameter, made in this function.
    Boxed,
    /// Each is a small number.
    Small,
    /// The first one is, or the last.
    FirstSmall,
    LastSmall,
    /// The last one is the first.
    Twice,
}

impl Told {
    /// What can be told of `f`'s operand.
    fn of(f: CFn) -> &'static [Told] {
        match f {
            CFn::Word(_, WordOp::Div | WordOp::Mod) => &[Told::Nothing, Told::Literal],
            CFn::Word(Word::U64 | Word::Usize, WordOp::ToNat) => &[Told::Nothing, Told::Masked],
            CFn::Word(_, WordOp::OfNat | WordOp::OfInt) => &[Told::Nothing, Told::Boxed],
            CFn::Nat(_) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
            ],
            _ => &[Told::Nothing],
        }
    }

    /// The namespace of the definitions in Lean.
    fn name(self) -> &'static str {
        match self {
            Told::Nothing => "",
            Told::Literal => "byLiteral.",
            Told::Masked => "ofMasked.",
            Told::Boxed => "ofBoxed.",
            Told::Small => "ofSmall.",
            Told::FirstSmall => "ofFirstSmall.",
            Told::LastSmall => "ofLastSmall.",
            Told::Twice => "ofItself.",
        }
    }
}

/// The definition of `f` in Lean, where this is `told`, for the machine that `jit` compiles for.
fn lean_name(jit: &Jit, f: CFn, told: Told) -> String {
    let of = if jit.by_borrow { "" } else { "noBorrow." };
    format!("{of}{}{}", told.name(), f.symbol())
}

/// The Cranelift function of `f` and nothing else, where this is `told`.
fn function(
    jit: &mut Jit,
    f: CFn,
    (params, result): &(Vec<ir::Type>, ir::Type),
    told: Told,
) -> ir::Function {
    let mut sig = jit.m().make_signature();
    sig.params.extend(params.iter().map(|t| AbiParam::new(*t)));
    sig.returns.push(AbiParam::new(*result));
    let name = Name::from_dotted(&format!("written.{}", lean_name(jit, f, told)));
    let id = jit
        .m()
        .declare_function(&name.to_string(), Linkage::Local, &sig)
        .unwrap();
    let code = ops::code(f).unwrap_or_else(|| panic!("no instructions for {}", f.symbol()));
    let mut made = None;
    let ty = *params.last().expect("an operand");
    aot::define_with(jit, id, sig, &name, |t, values| {
        let mut values = values.to_vec();
        let first = values[0];
        let last = values.last_mut().expect("an operand");
        match told {
            Told::Nothing | Told::Small | Told::FirstSmall | Told::LastSmall => {}
            Told::Twice => *last = first,
            Told::Literal => *last = t.b.ins().iconst(ty, LITERAL),
            Told::Masked => *last = t.b.ins().band_imm_u(*last, i64::MAX),
            Told::Boxed => *last = t.box_usize_small(*last),
        }
        let values = values.as_slice();
        let known = |k: usize| Known {
            small: match told {
                Told::Small => true,
                Told::FirstSmall => k == 0,
                Told::LastSmall => k + 1 == values.len(),
                _ => false,
            },
            literal: None,
        };
        let known: Vec<Known> = (0..values.len()).map(known).collect();
        let r = t.run(
            code,
            &Args {
                values,
                known: &known,
            },
        );
        t.b.ins().return_(&[r]);
        made = Some(t.b.func.clone());
        Ok(())
    })
    .unwrap();
    made.expect("it was compiled")
}

/// `f` as a definition of Lean's, each instruction a line and called as Cranelift calls it.
struct Lean<'a> {
    f: &'a ir::Function,
    out: String,
    /// The runtime's function that it calls, if any, and its type.
    big: Option<(String, Vec<ir::Type>, ir::Type)>,
    /// What this function calls, by the generator's numbers.
    names: &'a dyn Fn(ir::FuncRef) -> String,
}

impl Lean<'_> {
    fn v(&self, v: ir::Value) -> String {
        self.f.dfg.resolve_aliases(v).to_string()
    }

    fn all(&self, vs: &[ir::Value]) -> String {
        vs.iter().map(|v| format!(" {}", self.v(*v))).collect()
    }

    /// The instructions from the beginning of `b` to a `return`, after `n` spaces. (Where two ways meet, what's behind is written twice.)
    fn block(&mut self, b: ir::Block, n: usize) {
        let pad = " ".repeat(n);
        for i in self.f.layout.block_insts(b) {
            let data = &self.f.dfg.insts[i];
            let (op, args) = (data.opcode(), self.f.dfg.inst_args(i));
            let args = self.all(args);
            let results = self.f.dfg.inst_results(i);
            let line = match (data, results) {
                (I::UnaryImm { imm, .. }, [r]) if imm.bits() == LITERAL => {
                    format!("let {r} := literal")
                }
                (I::UnaryImm { imm, .. }, [r]) => {
                    let w = self.f.dfg.value_type(*r).bits();
                    let mask = u64::MAX >> (64 - w);
                    format!("let {r} := iconst {w} 0x{:x}", imm.bits() as u64 & mask)
                }
                (I::IntCompare { cond, .. }, [r]) => {
                    let cond = cond.to_static_str();
                    format!("let {r} := icmp_{cond}{args}")
                }
                (I::Unary { .. }, [r]) if matches!(op, O::Uextend | O::Sextend | O::Ireduce) => {
                    let w = self.f.dfg.value_type(*r).bits();
                    format!("let {r} := {op} {w}{args}")
                }
                (I::Binary { .. }, [r, flag]) => {
                    format!("let {r} := ({op}{args}).1\n{pad}let {flag} := ({op}{args}).2")
                }
                (I::Binary { .. }, [r]) if matches!(op, O::Sdiv | O::Srem | O::Udiv | O::Urem) => {
                    format!("let {r} ← {op}{args}")
                }
                (I::Unary { .. } | I::Binary { .. } | I::Ternary { .. }, [r]) => {
                    format!("let {r} := {op}{args}")
                }
                (I::Call { func_ref, .. }, [r]) => {
                    let ty = |v: ir::Value| self.f.dfg.value_type(v);
                    let name = (self.names)(*func_ref);
                    let line = format!("let {r} := {name}{args}");
                    let takes = self.f.dfg.inst_args(i).iter().map(|a| ty(*a));
                    self.big = Some((name, takes.collect(), ty(*r)));
                    line
                }
                (
                    I::MultiAry {
                        opcode: O::Return, ..
                    },
                    [],
                ) => format!("return{args}"),
                (I::Jump { destination, .. }, []) => {
                    let lists = &self.f.dfg.value_lists;
                    let to = destination.block(lists);
                    let given: Vec<_> = destination.args(lists).collect();
                    for (p, a) in self.f.dfg.block_params(to).iter().zip(given) {
                        let a = a.as_value().expect("a value");
                        let _ = writeln!(self.out, "{pad}let {p} := {}", self.v(a));
                    }
                    self.block(to, n);
                    return;
                }
                (I::Brif { arg, blocks, .. }, []) => {
                    let lists = &self.f.dfg.value_lists;
                    let to = blocks.map(|b| b.block(lists));
                    let _ = writeln!(self.out, "{pad}if {} != 0 then", self.v(*arg));
                    self.block(to[0], n + 2);
                    let _ = writeln!(self.out, "{pad}else");
                    self.block(to[1], n + 2);
                    return;
                }
                _ => panic!("no words for {}", self.f.dfg.display_inst(i)),
            };
            let _ = writeln!(self.out, "{pad}{line}");
        }
    }
}

/// `f` in Lean, where this is `told`.
fn definition(jit: &mut Jit, f: CFn, sig: &(Vec<ir::Type>, ir::Type), told: Told) -> String {
    let made = function(jit, f, sig, told);
    let entry = made.layout.entry_block().expect("a block");
    let names = |func: ir::FuncRef| {
        let ir::ExternalName::User(name) = made.dfg.ext_funcs[func].name else {
            panic!("a call of no function");
        };
        let id = made.params.user_named_funcs()[name].index;
        let declared = jit.m_ref().declarations();
        let of = declared.get_function_decl(cranelift_module::FuncId::from_u32(id));
        of.name.clone().expect("a C function's name")
    };
    let mut lean = Lean {
        f: &made,
        out: String::new(),
        big: None,
        names: &names,
    };
    let params = made.dfg.block_params(entry).iter().zip(&sig.0);
    let last = params.len() - 1;
    let params: String = params
        .enumerate()
        .map(|(k, (v, t))| match told {
            Told::Literal if k == last => format!(" (literal : BitVec {})", t.bits()),
            Told::Twice if k == last => String::new(),
            _ => format!(" ({v} : BitVec {})", t.bits()),
        })
        .collect();
    lean.block(entry, 2);
    let big = lean.big.map_or(String::new(), |(name, takes, gives)| {
        let takes = takes.iter().map(|t| format!("BitVec {} → ", t.bits()));
        let takes: String = takes.collect();
        format!(" ({name} : {takes}BitVec {})", gives.bits())
    });
    let (body, bits) = (lean.out, sig.1.bits());
    let name = lean_name(jit, f, told);
    format!("def {name}{big}{params} : Option (BitVec {bits}) := do\n{body}\n")
}

/// Every function on words that has instructions, in Lean.
fn written() -> String {
    let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    abi::load_toolchain(&slean_base::toolchain::Toolchain::at(&stock)).expect("its runtime");
    let env = std::sync::Arc::new(test_env::Decls::new(Default::default()));
    let mut jit = Jit::new(env.clone(), env).unwrap();
    let mut out = String::new();
    for f in CFn::all() {
        let Some(sig) = signature(f) else { continue };
        // (whatever machine this is: the instructions for each)
        let machines: &[bool] = match f {
            CFn::Nat(NatOp::Sub) => &[true, false],
            _ => &[true],
        };
        for &by_borrow in machines {
            jit.by_borrow = by_borrow;
            for told in Told::of(f) {
                out.push_str(&definition(&mut jit, f, &sig, *told));
            }
        }
    }
    out
}

const BEGINS: &str = "/-! ## The instructions, as slean's code generator writes them -/\n";
const ENDS: &str = "/-! ## The proofs -/\n";

/// spec 015 FR110: what `proofs/MachineCode.lean` proves something about is what the code generator emits.
#[test]
fn the_proved_instructions_are_the_generators() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/MachineCode.lean");
    let text = std::fs::read_to_string(file).unwrap();
    let (before, rest) = text.split_once(BEGINS).expect("where they begin");
    let (has, after) = rest.split_once(ENDS).expect("where they end");
    let writes = format!("\n{}", written());
    if has != writes {
        let new = std::env::temp_dir().join("MachineCode.lean");
        std::fs::write(&new, format!("{before}{BEGINS}{writes}{ENDS}{after}")).unwrap();
        let first = has.lines().zip(writes.lines()).find(|(a, b)| a != b);
        panic!(
            "the file has other instructions ({first:?}); with these it is {}",
            new.display()
        );
    }
}
