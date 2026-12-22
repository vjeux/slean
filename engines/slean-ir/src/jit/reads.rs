//! spec 015 FR7: what a unit was compiled from besides its own declarations, so that it is compiled
//! again when any of it changes.
//!
//! The compiler's passes are given a [`Recording`] and nothing else: the environment behind it is
//! private to this module. A question about another module's declaration is therefore always on
//! record, whichever pass asks and whatever it does with the answer, and the only way to another
//! module's code is to ask for its body.

use crate::code::{Code, FnId, FxSet, name_of};
use crate::fileenv::ModuleInfo;
use crate::interp::Env;
use crate::jit::JitEnv;
use crate::name::Name;
use crate::types::{Callable, Decl, Signature};
use slean_base::sync::{Arc, Mutex};
use std::collections::BTreeSet;

/// What is asked of a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Question {
    /// How it is called, by which symbol, and what initializes it: all but its body.
    Signature,
    /// All of it.
    Body,
    /// What its type and its code say of its values and effects (spec 047).
    Facts,
}

/// 128 bits of a BLAKE3 hash of what an environment answers: "no such declaration" is an answer.
/// It depends on contents alone, never on an address or an interned id, so that answers compare
/// between processes.
pub type Answer = u128;

/// What `env` answers to `q` of `f`.
pub fn answer(env: &dyn JitEnv, f: &Name, q: Question) -> Answer {
    match q {
        Question::Signature => hash_of(&(
            env.signature(f).map(|s| {
                let ext = s.ext().map(<[_]>::to_vec);
                (s.params().to_vec(), s.result_type().clone(), ext)
            }),
            env.symbol_stem(f),
            env.export_name(f),
            env.has_init_attr(f),
            env.regular_init_fn_name(f),
        )),
        Question::Body => hash_of(&env.body(f)),
        Question::Facts => hash_of(&env.facts(f)),
    }
}

/// What a module's object takes from the module itself besides its declarations: its package and
/// imports, whose initializers its own calls, and which of its declarations it initializes, how
/// and when.
pub fn module_answer(m: &ModuleInfo) -> Answer {
    let mut meta: Vec<&Name> = m.meta.iter().collect();
    meta.sort();
    let imported = (&m.imports, m.uses_lean);
    let own = (&m.decls, &m.inits, meta);
    hash_of(&(&m.name, &m.package, m.is_module, imported, own))
}

fn hash_of(x: &impl std::hash::Hash) -> Answer {
    /// What a `Hash` implementation writes, all of it.
    struct Written(Vec<u8>);

    impl std::hash::Hasher for Written {
        fn write(&mut self, bytes: &[u8]) {
            self.0.extend_from_slice(bytes);
        }

        fn finish(&self) -> u64 {
            unreachable!("hashed whole")
        }
    }

    let mut w = Written(Vec::new());
    x.hash(&mut w);
    let mut out = [0; 16];
    out.copy_from_slice(&blake3::hash(&w.0).as_bytes()[..16]);
    Answer::from_le_bytes(out)
}

/// The questions a compilation asked, and a hash of all the answers it got.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reads {
    pub questions: BTreeSet<(Name, Question)>,
    pub answers: Answer,
}

impl Reads {
    /// `questions` and what `now` answers to them ([`answer`]).
    fn new(questions: BTreeSet<(Name, Question)>, now: impl Fn(&Name, Question) -> Answer) -> Self {
        let answers = Self::ask(&questions, now);
        Reads { questions, answers }
    }

    /// Whether `now` answers every question as the compilation's environment did.
    pub fn hold(&self, now: impl Fn(&Name, Question) -> Answer) -> bool {
        Self::ask(&self.questions, now) == self.answers
    }

    fn ask(
        questions: &BTreeSet<(Name, Question)>,
        now: impl Fn(&Name, Question) -> Answer,
    ) -> Answer {
        let answers: Vec<Answer> = questions.iter().map(|(f, q)| now(f, *q)).collect();
        hash_of(&answers)
    }
}

/// The environment a unit compiles in: `env`, every question about a declaration kept.
pub(super) struct Recording {
    env: Arc<dyn JitEnv>,
    own: FxSet<Name>,
    /// Whether the unit may be compiled with what the declarations' types say (spec 047): an
    /// executable's object. One of the packages' library is not (a type can change while the IR stays
    /// the same, which its index says since it holds the `.olean`'s hash too: not tried since).
    facts: bool,
    asked: Mutex<BTreeSet<(Name, Question)>>,
}

impl Recording {
    /// `env` for the compilation of the declarations `own`.
    pub(super) fn new(env: Arc<dyn JitEnv>, own: FxSet<Name>, facts: bool) -> Self {
        Recording {
            env,
            own,
            facts,
            asked: Mutex::default(),
        }
    }

    /// What the compilation asked.
    pub(super) fn reads(&self) -> Reads {
        let asked = std::mem::take(&mut *self.asked.lock().unwrap());
        Reads::new(asked, |f, q| answer(&*self.env, f, q))
    }

    fn note(&self, f: &Name, q: Question) {
        // The code of the unit's own functions is what the unit is, which its owner compares
        // (a module's by its `.ir`).
        if q != Question::Body || !self.own.contains(f) {
            self.asked.lock().unwrap().insert((f.clone(), q));
        }
    }
}

impl JitEnv for Recording {
    fn signature(&self, f: &Name) -> Option<Signature> {
        self.note(f, Question::Signature);
        self.env.signature(f)
    }

    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        self.note(f, Question::Body);
        self.env.body(f)
    }

    fn facts(&self, f: &Name) -> Option<Arc<crate::facts::DeclFacts>> {
        if !self.facts {
            return None;
        }
        self.note(f, Question::Facts);
        self.env.facts(f)
    }

    fn places(&self, m: &Name) -> Result<crate::init_order::Places, String> {
        self.env.places(m)
    }

    fn id(&self, f: &Name) -> FnId {
        self.note(f, Question::Signature);
        self.env.id(f)
    }

    fn compiles(&self, d: &Decl) -> bool {
        if let Decl::Fdecl { body, .. } = d {
            let mut called = Vec::new();
            body.callees(&mut called);
            for f in &called {
                self.note(f, Question::Signature);
            }
        }
        self.env.compiles(d)
    }
}

impl Env for Recording {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.note(&name_of(f), Question::Body);
        self.env.code(f)
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.note(f, Question::Body);
        self.env.sorry_dep(f)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        self.note(f, Question::Signature);
        self.env.symbol_stem(f)
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        self.note(f, Question::Signature);
        self.env.export_name(f)
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        self.note(f, Question::Signature);
        self.env.has_init_attr(f)
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.note(f, Question::Signature);
        self.env.regular_init_fn_name(f)
    }

    fn main_returns_uint32(&self) -> bool {
        self.env.main_returns_uint32()
    }

    fn identity(&self) -> (usize, usize) {
        self.env.identity()
    }

    fn closure_ctx(&self) -> (crate::abi::Obj, crate::abi::Obj) {
        self.env.closure_ctx()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code::FxMap;
    use crate::jit::test_env::Decls;
    use crate::types::{
        Arg, DeclInfo, Expr, ExternEntry, FnBody, Instr, IrType, LitObj, LitVal, Nat, Param,
        Terminal, VarId,
    };

    fn name(s: &str) -> Name {
        Name::from_dotted(s)
    }

    fn param(x: VarId) -> Param {
        Param {
            x,
            borrow: true,
            ty: IrType::TObject,
        }
    }

    /// `f x_1 … : tobj := <instrs>; ret x_<ret>`, of `params` parameters.
    fn function(f: &str, params: u32, instrs: Vec<Instr>, ret: VarId) -> Decl {
        Decl::Fdecl {
            name: name(f),
            params: (1..=params).map(param).collect(),
            ty: IrType::TObject,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(ret)),
            },
            info: DeclInfo::default(),
        }
    }

    fn call(x: VarId, f: &str, args: &[VarId]) -> Instr {
        let args = args.iter().map(|&a| Arg::Var(a)).collect();
        Instr::Vdecl(x, IrType::TObject, Expr::Fap(name(f), args))
    }

    fn lit(x: VarId, n: u64) -> Instr {
        let n = LitVal::Num(Nat::Small(n));
        Instr::Vdecl(x, IrType::TObject, Expr::Lit(n, LitObj::default()))
    }

    /// Module `A`: `A.use x := x + B.limit` and `A.call x := B.step x`; module `B`, as given.
    fn program(limit: u64, step: Decl) -> Arc<Decls> {
        let add = Decl::Extern {
            name: name("Nat.add"),
            params: vec![param(1), param(2)],
            ty: IrType::TObject,
            ext: vec![ExternEntry::Standard(name("all"), "lean_nat_add".into())],
        };
        let decls = [
            add,
            function(
                "A.use",
                1,
                vec![call(2, "B.limit", &[]), call(3, "Nat.add", &[1, 2])],
                3,
            ),
            function("A.call", 1, vec![call(2, "B.step", &[1])], 2),
            function("B.limit", 0, vec![lit(1, limit)], 1),
            step,
        ];
        let by_name: FxMap<Name, Arc<Decl>> = decls
            .into_iter()
            .map(|d| (d.name().clone(), Arc::new(d)))
            .collect();
        Arc::new(Decls::new(by_name))
    }

    /// `B.step x := x + n`.
    fn step(n: u64) -> Decl {
        let body = vec![lit(2, n), call(3, "Nat.add", &[1, 2])];
        function("B.step", 1, body, 3)
    }

    /// spec 015 FR7: an object is current while everything it was compiled from is, and no longer.
    /// `A.use` holds the value of `B.limit` (spec 046 FR11), so `A`'s object is not current once
    /// `B.limit` is another number, `A`'s own IR the same; that value was left out of the object's
    /// record, and `A.use 1` was 11 for good after `limit` went from 10 to 20 (Dec 21). `A.call`
    /// only calls `B.step`: another body of it leaves the object current (it is not compiled again),
    /// another way to call it does not.
    #[test]
    fn an_object_is_current_while_every_body_it_was_compiled_from_is() {
        crate::abi::load_toolchain(&crate::abi::toolchain_dir().expect("a Lean toolchain"))
            .expect("load libleanshared");
        let dir = std::env::temp_dir().join(format!("slean-ir-reads-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let info = Arc::new(ModuleInfo {
            name: name("A"),
            package: None,
            is_module: false,
            imports: vec![(name("B"), false, None)],
            decls: vec![name("A.call"), name("A.use")],
            inits: vec![],
            meta: Default::default(),
            uses_lean: false,
        });
        let env = program(10, step(1));
        let out = dir.join("A.o");
        let stats = crate::jit::aot::compile_module(env, info, &out).expect("compiled");
        let _ = std::fs::remove_dir_all(&dir);
        let current = |now: Arc<Decls>| stats.reads.hold(|f, q| answer(&*now, f, q));
        assert!(current(program(10, step(1))), "nothing changed");
        assert!(!current(program(20, step(1))), "a constant it holds");
        assert!(current(program(10, step(2))), "code it only calls");
        let two = function("B.step", 2, vec![call(3, "Nat.add", &[1, 2])], 3);
        assert!(!current(program(10, two)), "how it calls that code");
    }
}
