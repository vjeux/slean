//! spec 015 FR110: the instructions that run in place of `lean.h`'s functions on words, written out in Lean as the code generator gives
//! them to Cranelift. `proofs/MachineCode.lean` has them between two lines, and proves of each that it gives what Lean's definition does.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use cranelift_codegen::ir::{self, AbiParam, InstBuilder as _, InstructionData as I, Opcode as O};
use cranelift_module::Linkage;

use super::ops::{self, Args, Known};
use super::{Jit, aot, test_env};
use crate::abi;
use crate::c_fn::{CFn, FloatOp, NatOp, ScalarsOp, Word, WordOp};
use crate::name::Name;

/// The arguments and the result of `f` in C, where they are numbers. An object is one, too: its address, and so is a natural number or an
/// integer, or a small one with its tag.
fn signature(f: CFn) -> Option<(Vec<ir::Type>, ir::Type)> {
    use ir::types::{F64, I8, I64};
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
        CFn::Float(f, op) => {
            let x = ops::float(f);
            match op {
                FloatOp::Add | FloatOp::Sub | FloatOp::Mul | FloatOp::Div => (vec![x; 2], x),
                FloatOp::Minimum | FloatOp::Maximum => (vec![x; 2], x),
                FloatOp::MinimumNumber | FloatOp::MaximumNumber => (vec![x; 2], x),
                FloatOp::Negate => (vec![x], x),
                FloatOp::Beq | FloatOp::DecLt | FloatOp::DecLe => (vec![x; 2], I8),
                FloatOp::ToBits => (vec![x], x.as_int()),
                FloatOp::OfBits => (vec![x.as_int()], x),
            }
        }
        CFn::OfFloat(f, w) => (vec![ops::float(f)], ty(w)),
        CFn::ToFloat(w, f) => (vec![ty(w)], ops::float(f)),
        CFn::ToOther(f) => (vec![ops::float(f)], ops::float(f.other())),
        CFn::Scalars(op) => match op {
            ScalarsOp::Size | ScalarsOp::BytesSize | ScalarsOp::FloatsSize => (vec![I64], I64),
            ScalarsOp::BytesFGet | ScalarsOp::BytesUGet | ScalarsOp::BytesGet => (vec![I64; 2], I8),
            ScalarsOp::FloatsFGet | ScalarsOp::FloatsUGet | ScalarsOp::FloatsGet => {
                (vec![I64; 2], F64)
            }
            ScalarsOp::BytesFSet | ScalarsOp::BytesUSet | ScalarsOp::BytesSet => {
                (vec![I64, I64, I8], I64)
            }
            ScalarsOp::FloatsFSet | ScalarsOp::FloatsUSet | ScalarsOp::FloatsSet => {
                (vec![I64, I64, F64], I64)
            }
            ScalarsOp::BytesPush => (vec![I64, I8], I64),
            ScalarsOp::FloatsPush => (vec![I64, F64], I64),
            // (calls)
            ScalarsOp::BytesEmpty | ScalarsOp::FloatsEmpty => return None,
        },
        CFn::Math(..) | CFn::Nat(_) | CFn::Int(_) => return None,
        CFn::Array(_) | CFn::String(_) => return None,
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
    /// The second one, an array's index, is a small number.
    AtSmall,
    /// It's the box of a number, the parameter, made in this function.
    AtBoxed,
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
            CFn::Scalars(op) => match op {
                ScalarsOp::BytesGet
                | ScalarsOp::BytesSet
                | ScalarsOp::FloatsGet
                | ScalarsOp::FloatsSet => &[Told::Nothing, Told::AtSmall, Told::AtBoxed],
                ScalarsOp::BytesFGet
                | ScalarsOp::BytesFSet
                | ScalarsOp::FloatsFGet
                | ScalarsOp::FloatsFSet => &[Told::Nothing, Told::AtBoxed],
                _ => &[Told::Nothing],
            },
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
            Told::AtSmall => "atSmall.",
            Told::AtBoxed => "atBoxed.",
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
        if told == Told::AtBoxed {
            values[1] = t.box_usize_small(values[1]);
        }
        let last = values.last_mut().expect("an operand");
        match told {
            Told::Nothing | Told::Small | Told::FirstSmall | Told::LastSmall => {}
            Told::AtSmall | Told::AtBoxed => {}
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
                Told::AtSmall => k == 1,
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
    calls: Option<(String, Vec<ir::Type>, ir::Type)>,
    /// What this function calls, by the generator's numbers.
    names: &'a dyn Fn(ir::FuncRef) -> String,
    /// Whether it changes memory, `m`: it returns that as well, and the function that it calls does too.
    changes: bool,
    /// The values that an instruction reads.
    read: BTreeSet<ir::Value>,
}

impl Lean<'_> {
    fn v(&self, v: ir::Value) -> String {
        self.f.dfg.resolve_aliases(v).to_string()
    }

    fn all(&self, vs: &[ir::Value]) -> String {
        vs.iter().map(|v| format!(" {}", self.v(*v))).collect()
    }

    fn ty(&self, v: ir::Value) -> ir::Type {
        self.f.dfg.value_type(v)
    }

    /// Where `to` goes, its parameters given, after `n` spaces.
    fn go(&mut self, to: ir::BlockCall, n: usize) {
        let pad = " ".repeat(n);
        let lists = &self.f.dfg.value_lists;
        let given: Vec<_> = to.args(lists).collect();
        let to = to.block(lists);
        for (p, a) in self.f.dfg.block_params(to).iter().zip(given) {
            let a = a.as_value().expect("a value");
            let _ = writeln!(self.out, "{pad}let {p} := {}", self.v(a));
        }
        self.block(to, n);
    }

    /// The instructions from the beginning of `b` to a `return`, after `n` spaces. (Where two ways meet, what's behind is written twice.)
    fn block(&mut self, b: ir::Block, n: usize) {
        let pad = " ".repeat(n);
        for i in self.f.layout.block_insts(b) {
            let data = &self.f.dfg.insts[i];
            let (op, of) = (data.opcode(), self.f.dfg.inst_args(i));
            let args = self.all(of);
            let results = self.f.dfg.inst_results(i);
            // (an instruction on floating-point numbers has their type in its name; which bits it gives for what's no number, the
            // processor chooses)
            let floats = of.iter().map(|v| self.ty(*v)).find(|t| t.is_float());
            let on = floats.map_or(op.to_string(), |t| format!("{op}_{t}"));
            let line = match (data, results) {
                (I::UnaryImm { imm, .. }, [r]) if imm.bits() == LITERAL => {
                    format!("let {r} := literal")
                }
                (I::UnaryImm { imm, .. }, [r]) => {
                    let w = self.ty(*r).bits();
                    let mask = u64::MAX >> (64 - w);
                    format!("let {r} := iconst {w} 0x{:x}", imm.bits() as u64 & mask)
                }
                (I::UnaryIeee64 { imm, .. }, [r]) => {
                    format!("let {r} := f64const 0x{:x}", imm.bits())
                }
                (I::UnaryIeee32 { imm, .. }, [r]) => {
                    format!("let {r} := f32const 0x{:x}", imm.bits())
                }
                (I::IntCompare { cond, .. }, [r]) => {
                    let cond = cond.to_static_str();
                    format!("let {r} := icmp_{cond}{args}")
                }
                (I::FloatCompare { cond, .. }, [r]) => {
                    let ty = floats.expect("two of them");
                    format!("let {r} := fcmp_{cond}_{ty}{args}")
                }
                (I::Load { offset, .. }, [r]) if op == O::Load => {
                    let (w, at) = (self.ty(*r).bits(), i32::from(*offset));
                    format!("let {r} := load {w} m{args} {at}")
                }
                (I::Store { offset, .. }, []) if op == O::Store => {
                    format!("let m := store m{args} {}", i32::from(*offset))
                }
                (I::LoadNoOffset { .. }, [r]) if op == O::Bitcast => {
                    format!("let {r} := bitcast{args}")
                }
                (I::Unary { .. }, [r]) if matches!(op, O::Uextend | O::Sextend | O::Ireduce) => {
                    format!("let {r} := {op} {}{args}", self.ty(*r).bits())
                }
                (I::Unary { .. }, [r]) if matches!(op, O::FcvtToUintSat | O::FcvtToSintSat) => {
                    format!("let {r} := {on} {}{args}", self.ty(*r).bits())
                }
                (I::Unary { .. }, [r]) if matches!(op, O::FcvtFromUint | O::FcvtFromSint) => {
                    format!("let {r} := {op}_{}{args}", self.ty(*r))
                }
                (I::Binary { .. }, [r, flag]) => {
                    format!("let {r} := ({op}{args}).1\n{pad}let {flag} := ({op}{args}).2")
                }
                (I::Binary { .. }, [r]) if matches!(op, O::Sdiv | O::Srem | O::Udiv | O::Urem) => {
                    format!("let {r} ← {op}{args}")
                }
                (I::Unary { .. }, [r]) if op == O::Fneg => format!("let {r} := {on}{args}"),
                (I::Unary { .. } | I::Binary { .. }, [r]) if floats.is_some() => {
                    format!("let {r} := {on} cpu{args}")
                }
                (I::Unary { .. } | I::Binary { .. } | I::Ternary { .. }, [r]) => {
                    format!("let {r} := {op}{args}")
                }
                (I::Call { func_ref, .. }, [r]) => {
                    let name = (self.names)(*func_ref);
                    let takes = of.iter().map(|a| self.ty(*a)).collect();
                    let line = match self.changes {
                        true => {
                            format!(
                                "let {r} := ({name} m{args}).2\n{pad}let m := ({name} m{args}).1"
                            )
                        }
                        false => format!("let {r} := {name}{args}"),
                    };
                    self.calls = Some((name, takes, self.ty(*r)));
                    line
                }
                (I::MultiAry { .. }, []) if op == O::Return => match self.changes {
                    true => format!("return (m,{args})"),
                    false => format!("return{args}"),
                },
                (I::Jump { destination, .. }, []) => {
                    self.go(*destination, n);
                    return;
                }
                (I::Brif { arg, blocks, .. }, []) => {
                    let _ = writeln!(self.out, "{pad}if {} != 0 then", self.v(*arg));
                    self.go(blocks[0], n + 2);
                    let _ = writeln!(self.out, "{pad}else");
                    self.go(blocks[1], n + 2);
                    return;
                }
                _ => panic!("no words for {}", self.f.dfg.display_inst(i)),
            };
            // (Lean asks for this name where nobody reads the value)
            let line = match results {
                [r] if !self.read.contains(r) => {
                    line.replacen(&format!("let {r} "), &format!("let _{r} "), 1)
                }
                _ => line,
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
    // (what an array's function calls makes another array)
    let changes = made.layout.blocks().any(|b| {
        let mut all = made.layout.block_insts(b);
        all.any(|i| made.dfg.insts[i].opcode() == O::Store)
    });
    let all = made.layout.blocks();
    let all = all.flat_map(|b| made.layout.block_insts(b));
    let read = all.flat_map(|i| made.dfg.inst_values(i));
    let read = read.map(|v| made.dfg.resolve_aliases(v)).collect();
    let mut lean = Lean {
        f: &made,
        read,
        out: String::new(),
        calls: None,
        names: &names,
        changes,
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
    let (body, gives) = (lean.out, format!("BitVec {}", sig.1.bits()));
    let gives = match changes {
        true => format!("Mem × {gives}"),
        false => gives,
    };
    let calls = lean.calls.map_or(String::new(), |(name, takes, r)| {
        let takes = takes.iter().map(|t| format!("BitVec {} → ", t.bits()));
        let takes: String = takes.collect();
        let (from, to) = if changes {
            ("Mem → ", "Mem × ")
        } else {
            ("", "")
        };
        format!(" ({name} : {from}{takes}{to}BitVec {})", r.bits())
    });
    let cpu = if body.contains(" cpu ") {
        " (cpu : Cpu)"
    } else {
        ""
    };
    let m = if body.contains(" m ") {
        " (m : Mem)"
    } else {
        ""
    };
    let name = lean_name(jit, f, told);
    format!("def {name}{calls}{cpu}{m}{params} : Option ({gives}) := do\n{body}\n")
}

/// Every function on words, on floating-point numbers and on arrays of either that has instructions, in Lean.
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
