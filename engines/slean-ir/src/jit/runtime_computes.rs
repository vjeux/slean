//! spec 015 FR120, spec 010 FR111: the functions of Lean's library that the runtime computes, in the library that users' programs are linked with
//! (`libInit.a`).
//!
//! Lean defines `Nat.testBit` by a shift of the whole number, and `Nat.reprFast` by a long division for each digit. Each of these functions is compiled there
//! like any other, and first asks the runtime's, where that's worth a call. A theorem about the very declaration, for all arguments, says that what
//! the runtime gives is what the definition does (`proofs/big-numbers`, `BigNumbers`). What the runtime has no answer for, Lean's own code computes.
//! (A number below zero or an object around a small one, which `unsafe` code makes, is in no theorem: a test holds these to stock Lean.)
//!
//! `lean` itself has the same functions under the names of Lean's (slean-init's ports): the interpreter, code compiled just in time and a precompiled
//! library call them there.

use cranelift_codegen::ir::{self, InstBuilder as _};

use super::{Jit, Translator, cl_ty};
use crate::c_types::declared;
use crate::code::name_of;
use crate::name::Name;
use crate::types::Callable;

/// A function of the library that the runtime has another for.
pub struct Computed {
    /// Lean's declaration, as the library's code calls it, and its type in C, which is the other one's too.
    pub declaration: &'static str,
    pub ty: &'static str,
    /// The runtime's function. It borrows its arguments, reads them, and keeps none.
    pub symbol: &'static str,
    /// It's asked where one of these arguments isn't a small number, one that a word holds beside its tag; always, where there is none.
    worth: &'static [usize],
    pub answers: Answers,
    /// The theorem of `proofs/big-numbers` that says so.
    pub theorem: &'static str,
}

impl Computed {
    /// An error if the declaration `d` of that name has other types than the runtime's function.
    fn fits(&self, d: &impl Callable) -> Result<(), String> {
        let ty = declared(d);
        match ty == self.ty {
            true => Ok(()),
            false => Err(format!(
                "`{}` is '{ty}' here, and the runtime's `{}` '{}'",
                self.declaration, self.symbol, self.ty
            )),
        }
    }
}

/// For which arguments the runtime's function has an answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answers {
    Always,
    /// It gives a null pointer where it has none.
    OrNull,
}

use Answers::{Always, OrNull};

const fn of(
    declaration: &'static str,
    ty: &'static str,
    symbol: &'static str,
    worth: &'static [usize],
    answers: Answers,
    theorem: &'static str,
) -> Computed {
    Computed {
        declaration,
        ty,
        symbol,
        worth,
        answers,
        theorem,
    }
}

/// All of them. (A function some of whose parameters it needs not is called by its reduced version.)
pub const COMPUTED: &[Computed] = &[
    of(
        "Nat.testBit",
        "uint8_t(lean_object*, lean_object*)",
        "slean_nat_test_bit",
        &[0],
        Always,
        "Library.lean test_bit_right",
    ),
    of(
        "Nat.sqrt",
        "lean_object*(lean_object*)",
        "slean_nat_sqrt",
        &[],
        Always,
        "Library.lean sqrt_right",
    ),
    of(
        "Nat.reprFast",
        "lean_object*(lean_object*)",
        "slean_nat_repr",
        &[0],
        OrNull,
        "Library.lean repr_right",
    ),
    of(
        "String.Slice.toNat?",
        "lean_object*(lean_object*)",
        "slean_slice_to_nat_opt",
        &[],
        Always,
        "Library.lean slice_to_nat_opt_right",
    ),
    of(
        "String.Slice.toNat!",
        "lean_object*(lean_object*)",
        "slean_slice_to_nat",
        &[],
        OrNull,
        "Library.lean slice_to_nat_right",
    ),
];

impl Jit {
    /// The runtime's function that the code of `f` asks first, if this is Lean's library for users' programs.
    pub(super) fn computed(&self, f: &Name) -> Option<&'static Computed> {
        if !self.asks_the_runtime() {
            return None;
        }
        of_the_runtime(f)
    }
}

/// The runtime's function that the library's code of `f` asks first.
pub(crate) fn of_the_runtime(f: &Name) -> Option<&'static Computed> {
    let f = f.to_string();
    COMPUTED.iter().find(|c| c.declaration == f)
}

impl Translator<'_, '_> {
    /// Before the code of a function of [`COMPUTED`]: returns what the runtime's function gives, where it's asked and has an answer.
    pub(super) fn ask_the_runtime(&mut self) -> Result<(), String> {
        let Some(f) = self.jit.computed(name_of(self.self_id)) else {
            return Ok(());
        };
        if let Some(super::Defined { judged: d, .. }) = &self.jit.now {
            f.fits(&**d.decl())?;
        }
        let params = self.params.clone();
        let args: Vec<ir::Value> = params.iter().map(|p| self.get(p.x)).collect();
        let own = self.b.create_block();
        let ask = self.b.create_block();
        // (whether they are all small, by their tags)
        let tags = f.worth.iter().map(|k| args[*k]).collect::<Vec<_>>();
        let tags = (tags.into_iter()).reduce(|a, b| self.b.ins().band(a, b));
        match tags {
            None => self.b.ins().jump(ask, &[]),
            Some(tags) => {
                let small = self.b.ins().band_imm_u(tags, 1);
                self.b.ins().brif(small, own, &[], ask, &[])
            }
        };
        self.b.switch_to_block(ask);
        let asks = |t: &mut Self| {
            let types: Vec<ir::Type> = params.iter().map(|p| cl_ty(&p.ty)).collect();
            let given = t.b.func.signature.returns[0].value_type;
            let answer = t.linked_call(f.symbol, &types, given, &args);
            let answer = answer.expect("each gives something");
            if f.answers == OrNull {
                let has_one = t.b.create_block();
                t.b.ins().brif(answer, has_one, &[], own, &[]);
                t.b.switch_to_block(has_one);
            }
            // (the runtime's function borrowed what this one takes)
            for (p, x) in params.iter().zip(&args) {
                if !p.borrow && p.ty.is_obj() {
                    t.dec(*x, true);
                }
            }
            t.b.ins().return_(&[answer]);
        };
        match f.worth {
            [] => asks(self),
            // (most numbers of most programs are small)
            _ => {
                self.b.set_cold_block(ask);
                self.cold_code(asks);
            }
        }
        self.b.switch_to_block(own);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{Arg, Decl, FnBody, IrType, Param, Terminal};

    /// spec 015 FR120: each function is there once, under a name that Lean reads as it's printed, and the runtime's is slean's own.
    #[test]
    fn each_function_is_there_once() {
        let mut seen = crate::code::FxSet::default();
        for c in COMPUTED {
            assert_eq!(Name::from_dotted(c.declaration).to_string(), c.declaration);
            assert!(seen.insert(c.declaration) && seen.insert(c.symbol));
            assert!(c.symbol.starts_with("slean_"));
            // (a null pointer is no `Bool`)
            assert!(c.answers == Always || c.ty.starts_with("lean_object*("));
            assert!(
                c.worth
                    .iter()
                    .all(|k| *k < c.ty.matches("lean_object*").count())
            );
        }
    }

    /// spec 015 FR120: a declaration that another version of Lean gives other types doesn't get the runtime's function.
    #[test]
    fn a_declaration_of_other_types_is_refused() {
        let decl = |params: &[IrType], ty| {
            let param = |(x, ty): (u32, &IrType)| Param {
                x,
                borrow: true,
                ty: ty.clone(),
            };
            Decl::Fdecl {
                name: Name::from_dotted("Nat.testBit"),
                params: (1..).zip(params).map(param).collect(),
                ty,
                body: FnBody {
                    instrs: vec![],
                    term: Terminal::Ret(Arg::Erased),
                },
                info: Default::default(),
            }
        };
        let is_there = COMPUTED.iter().find(|c| c.declaration == "Nat.testBit");
        let test_bit = is_there.expect("in the table");
        let nat = || IrType::TObject;
        assert_eq!(test_bit.fits(&decl(&[nat(), nat()], IrType::UInt8)), Ok(()));
        for (params, ty) in [
            (vec![nat()], IrType::UInt8),
            (vec![nat(), nat(), nat()], IrType::UInt8),
            (vec![nat(), IrType::USize], IrType::UInt8),
            (vec![nat(), nat()], nat()),
        ] {
            let said = test_bit.fits(&decl(&params, ty)).unwrap_err();
            assert!(
                said.ends_with("'uint8_t(lean_object*, lean_object*)'"),
                "{said}"
            );
        }
    }
}
