//! `match-fuzz` (spec 027 FR115): Lean programs, generated from a seed, about types of 3 to 64 constructors and functions by `match` on them.
//! Meta takes a wide `match` another way than a small one (FR74), and keeps a matcher from one question to the next, so a program asks much of
//! few functions: tactics, `#reduce`, and by hand `whnf`, `whnfCore`, `reduceMatcher?` and `isDefEq`, with the number that the next name gets.
//! Every third program is two of them in one file: two branches of one environment that grow by turns, in which the same names stand for
//! functions that are nearly the same, and a question for one is asked in the other, too. Ill-typed commands are as useful as well-typed ones:
//! their errors must be Lean's.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use slean_base::random::Random;
use std::fmt::Write as _;
use std::time::Duration;

/// How many programs the corpus generates, and which ones have two branches.
const PROGRAMS: usize = 300;
const TWO_IN: usize = 3;

/// The seed when none is given (`--seed`; each full check gives a new one, spec 004 FR82).
const SEED: u64 = 0x5eed_0e1a_b0c4_2026;

/// Where a program begins. (Official Lean needs more than the usual limit of heartbeats for one `simp` in some thousand programs.)
const HEAD: &str = "import Lean\nopen Lean Meta Elab\nset_option linter.unusedVariables false\nset_option maxHeartbeats 2000000\n";

/// What a constructor has.
#[derive(Clone, Copy, PartialEq)]
enum Field {
    Nat,
    Bool,
    Str,
    Char,
    /// One of the same type.
    Own,
    /// One of the type's parameter.
    Param,
    /// One of the type with this number.
    Of(usize),
}

struct Type {
    ctors: Vec<Vec<Field>>,
    has_param: bool,
}

struct Function {
    of: usize,
    more: Vec<Field>,
}

enum Command {
    Declares(String),
    /// A function by alternatives: its first line, and the patterns and the value of each.
    Function(String, Vec<(String, String)>),
    Asks(String),
}

impl Command {
    fn text(&self) -> String {
        match self {
            Command::Declares(s) | Command::Asks(s) => s.clone(),
            Command::Function(head, alternatives) => {
                alternatives.iter().fold(head.clone(), |s, (left, right)| {
                    format!("{s}\n  | {left} => {right}")
                })
            }
        }
    }
}

struct Gen {
    rng: Random,
    types: Vec<Type>,
    functions: Vec<Function>,
    commands: Vec<Command>,
}

/// The variables that a pattern has bound: numbers, those of the function's own type, and how many of both.
#[derive(Default)]
struct Bound {
    nats: Vec<String>,
    own: Vec<String>,
    all: usize,
}

impl Bound {
    fn fresh(&mut self) -> String {
        self.all += 1;
        format!("v{}", self.all)
    }
}

impl Gen {
    fn one_in(&mut self, n: u64) -> bool {
        self.rng.chance(1, n)
    }

    fn of(&mut self, xs: &[&str]) -> String {
        (*self.rng.pick(xs)).to_owned()
    }

    /// The type `t` as a function's parameter: at `Nat` where it has a parameter itself.
    fn type_name(&self, t: usize) -> String {
        match self.types[t].has_param {
            true => format!("(T{t} Nat)"),
            false => format!("T{t}"),
        }
    }

    fn field_type(&self, f: Field) -> String {
        match f {
            Field::Nat | Field::Param => "Nat".into(),
            Field::Bool => "Bool".into(),
            Field::Str => "String".into(),
            Field::Char => "Char".into(),
            Field::Own => unreachable!("a field of a constructor alone"),
            Field::Of(t) => self.type_name(t),
        }
    }

    /// A closed value of the type `t`, constructors within constructors `depth` deep.
    fn value(&mut self, t: usize, depth: usize) -> String {
        let ctors = &self.types[t].ctors;
        let is_leaf = |c: &Vec<Field>| !c.iter().any(|f| matches!(f, Field::Own | Field::Of(_)));
        let c = match depth {
            0 => ctors.iter().position(is_leaf).unwrap_or(0),
            _ => self.rng.below(ctors.len()),
        };
        let fields = self.types[t].ctors[c].clone();
        let args = fields.into_iter().map(|f| {
            let arg = match f {
                Field::Own => self.value(t, depth.saturating_sub(1)),
                f => self.literal(f, depth.saturating_sub(1)),
            };
            format!(" {arg}")
        });
        let args: String = args.collect();
        format!("(T{t}.c{c}{args})")
    }

    fn literal(&mut self, f: Field, depth: usize) -> String {
        match f {
            Field::Nat | Field::Param => self.of(&["0", "1", "2", "3", "7", "100"]),
            Field::Bool => self.of(&["true", "false"]),
            Field::Str => self.of(&["\"\"", "\"a\"", "\"ab\"", "\"é\""]),
            Field::Char => self.of(&["'a'", "'b'", "'\\n'", "'é'"]),
            Field::Own => unreachable!("a field of a constructor alone"),
            Field::Of(t) => self.value(t, depth),
        }
    }

    /// A pattern for a field of the type `own`.
    fn pattern(&mut self, f: Field, own: usize, depth: usize, bound: &mut Bound) -> String {
        if self.one_in(3) {
            return "_".into();
        }
        match f {
            Field::Nat | Field::Param => match self.rng.below(4) {
                0 => self.of(&["0", "1", "2", "7"]),
                k => {
                    let v = bound.fresh();
                    bound.nats.push(v.clone());
                    match k == 1 && f == Field::Nat {
                        true => format!("({v} + {})", 1 + self.rng.below(3)),
                        false => v,
                    }
                }
            },
            Field::Own | Field::Of(_) => {
                let t = if let Field::Of(t) = f { t } else { own };
                if depth == 0 || self.one_in(3) {
                    let v = bound.fresh();
                    if f == Field::Own {
                        bound.own.push(v.clone());
                    }
                    return v;
                }
                let c = self.rng.below(self.types[t].ctors.len());
                self.constructor(t, c, depth - 1, bound)
            }
            f => self.literal(f, 0),
        }
    }

    fn constructor(&mut self, t: usize, c: usize, depth: usize, bound: &mut Bound) -> String {
        let fields = self.types[t].ctors[c].clone();
        if !fields.is_empty() && self.one_in(6) {
            return format!("(.c{c} ..)");
        }
        let mut s = format!(".c{c}");
        for f in fields {
            let _ = write!(s, " {}", self.pattern(f, t, depth, bound));
        }
        match s.contains(' ') {
            true => format!("({s})"),
            false => s,
        }
    }

    fn a_type(&mut self) {
        let t = self.types.len();
        let has_param = self.one_in(4);
        let n = match self.rng.below(4) {
            0 => 3 + self.rng.below(8),
            1 | 2 => 15 + self.rng.below(8),
            _ => 25 + self.rng.below(40),
        };
        let mut ctors = vec![vec![]];
        for _ in 1..n {
            let fields = *self.rng.pick(&[0, 0, 0, 1, 1, 2, 3]);
            let field = |_| match self.rng.below(9) {
                0..=2 => Field::Nat,
                3 => Field::Bool,
                4 => Field::Str,
                5 => Field::Char,
                6 if t > 0 && !self.types[t - 1].has_param => Field::Of(t - 1),
                7 if has_param => Field::Param,
                _ => Field::Own,
            };
            ctors.push((0..fields).map(field).collect());
        }
        let (param, own) = match has_param {
            true => (" (α : Type u)", format!("T{t} α")),
            false => ("", format!("T{t}")),
        };
        let mut s = format!("inductive T{t}{param} where");
        for (c, fields) in ctors.iter().enumerate() {
            let _ = write!(s, "\n  | c{c}");
            for (i, &f) in fields.iter().enumerate() {
                let ty = match f {
                    Field::Own => own.clone(),
                    Field::Param => "α".into(),
                    f => self.field_type(f),
                };
                let _ = write!(s, " (a{i} : {ty})");
            }
        }
        if self.one_in(3) {
            let of = [
                "DecidableEq",
                "Repr",
                "DecidableEq, Repr",
                "BEq",
                "Inhabited",
            ];
            let _ = write!(s, "\n  deriving {}", self.of(&of));
        }
        self.types.push(Type { ctors, has_param });
        self.commands.push(Command::Declares(s));
    }

    /// What an alternative gives: a number of those it has bound, or the function `me` of a part, with `rest` for the other arguments.
    fn body(&mut self, bound: &Bound, me: usize, rest: &str) -> String {
        let mut nat = || match bound.nats.is_empty() || self.one_in(3) {
            true => self.rng.below(9).to_string(),
            false => self.rng.pick(&bound.nats).clone(),
        };
        let [a, b, c, d] = [nat(), nat(), nat(), nat()];
        match self.rng.below(6) {
            0 => format!("{a} + {b}"),
            1 => format!("{a} * {b}"),
            2 | 3 if !bound.own.is_empty() => {
                let part = self.rng.pick(&bound.own);
                format!("f{me} {part}{rest} + {a}")
            }
            4 => format!("if {a} < {b} then {c} else {d}"),
            _ => a,
        }
    }

    /// A function to `Nat` by a `match` on a value of one type and on up to two more.
    fn a_function(&mut self) {
        let (me, of) = (self.functions.len(), self.rng.below(self.types.len()));
        let more: Vec<Field> = (0..self.rng.below(3))
            .map(|_| match self.rng.below(5) {
                0 | 1 => Field::Nat,
                2 => Field::Bool,
                3 => Field::Str,
                _ => Field::Of(self.rng.below(self.types.len())),
            })
            .collect();
        let rest: String = more
            .iter()
            .map(|&f| format!(" {}", self.literal(f, 0)))
            .collect();
        let mut head = match self.one_in(6) {
            true => self.of(&["@[reducible] ", "@[simp] ", "@[irreducible] ", "@[inline] "]),
            false => String::new(),
        };
        let _ = write!(head, "def f{me} : {} → ", self.type_name(of));
        for &f in &more {
            let _ = write!(head, "{} → ", self.field_type(f));
        }
        head.push_str("Nat");
        let how_many = match self.rng.below(3) {
            0 => 2 + self.rng.below(5),
            1 => 6 + self.rng.below(15),
            _ => 16 + self.rng.below(30),
        };
        let mut left: Vec<usize> = (0..self.types[of].ctors.len()).collect();
        let mut alternatives = Vec::new();
        for _ in 0..how_many {
            if left.len() < 2 {
                break;
            }
            let i = self.rng.below(left.len());
            // (now and then a constructor comes once more)
            let c = match self.one_in(10) {
                true => left[i],
                false => left.remove(i),
            };
            let mut bound = Bound::default();
            let mut patterns = match !more.is_empty() && self.one_in(25) {
                true => "_".to_owned(),
                false => self.constructor(of, c, 1, &mut bound),
            };
            for &f in &more {
                let _ = write!(patterns, ", {}", self.pattern(f, of, 1, &mut bound));
            }
            let value = self.body(&bound, me, &rest);
            alternatives.push((patterns, value));
        }
        let last = vec!["_"; 1 + more.len()].join(", ");
        alternatives.push((last, self.rng.below(5).to_string()));
        self.functions.push(Function { of, more });
        self.commands.push(Command::Function(head, alternatives));
    }

    /// `f`'s alternatives for the constructors `cs` of the type `t`, whatever their arguments are.
    fn by_constructor(
        &self,
        t: usize,
        cs: impl Iterator<Item = usize>,
        mut f: impl FnMut(usize) -> String,
    ) -> Vec<(String, String)> {
        cs.map(|c| {
            let any = " _".repeat(self.types[t].ctors[c].len());
            (format!(".c{c}{any}"), f(c))
        })
        .collect()
    }

    /// A type by a `match`, and a value of it for each constructor.
    fn a_family(&mut self) {
        let t = self.rng.below(self.types.len());
        let (ty, n) = (self.type_name(t), self.types[t].ctors.len());
        let kinds: Vec<usize> = (0..n).map(|_| self.rng.below(3)).collect();
        let values: Vec<String> = kinds
            .iter()
            .map(|k| match k {
                0 => format!("({} : Nat)", self.rng.below(9)),
                1 => "true".into(),
                _ => format!("({}, false)", self.rng.below(4)),
            })
            .collect();
        let types =
            self.by_constructor(t, 0..n, |c| ["Nat", "Bool", "Nat × Bool"][kinds[c]].into());
        let values = self.by_constructor(t, 0..n, |c| values[c].clone());
        self.commands.extend([
            Command::Function(format!("def Ty{t} : {ty} → Type"), types),
            Command::Function(format!("def val{t} : (t : {ty}) → Ty{t} t"), values),
        ]);
        for _ in 0..3 {
            let v = self.value(t, 1);
            for ask in [
                format!("example : val{t} {v} = val{t} {v} := rfl"),
                format!("#reduce val{t} {v}"),
                format!("example (x : Ty{t} {v}) : Nat := x"),
                format!("example : Ty{t} {v} = Bool := by simp [Ty{t}]"),
            ] {
                self.commands.push(Command::Asks(ask));
            }
        }
        self.commands.push(Command::Asks(format!(
            "example (t : {ty}) (h : Ty{t} t = Nat) : Ty{t} t = Nat := by unfold Ty{t} at *; split <;> simp_all"
        )));
    }

    /// One `match` with values of several universes: Lean has one matcher for all of them, at other levels each.
    fn at_several_levels(&mut self) {
        const TO: [(&str, [&str; 3], &str); 5] = [
            ("Nat", ["3", "8", "0"], "3"),
            ("Type", ["Nat", "Bool", "Unit"], "Nat"),
            ("Prop", ["True", "False", "1 = 1"], "True"),
            ("Type 1", ["Type", "(Nat → Type)", "PUnit"], "Type"),
            (
                "Bool → Nat",
                [
                    "(fun b => if b then 1 else 2)",
                    "(fun _ => 4)",
                    "(Bool.rec 1 2)",
                ],
                "(fun _ => 4)",
            ),
        ];
        let t = self.rng.below(self.types.len());
        let mut order: Vec<usize> = (0..self.types[t].ctors.len()).collect();
        self.rng.shuffle(&mut order);
        order.truncate(2 + self.rng.below(order.len().min(24) - 1));
        let (binder, ty) = match self.types[t].has_param {
            true => ("{α : Type u} ", format!("T{t} α")),
            false => ("", format!("T{t}")),
        };
        let mut said = Vec::new();
        for (i, (to, values, _)) in TO.iter().enumerate() {
            if self.one_in(5) {
                continue;
            }
            let picked: Vec<String> = order.iter().map(|_| self.of(values)).collect();
            let mut picked = picked.into_iter();
            let cs = order.iter().copied();
            let mut alternatives =
                self.by_constructor(t, cs, |_| picked.next().unwrap_or_default());
            alternatives.push(("_".into(), values[0].into()));
            let head = format!("def g{i} {binder}: {ty} → {to}");
            self.commands.push(Command::Function(head, alternatives));
            said.push(i);
        }
        for _ in 0..5 {
            if said.is_empty() {
                break;
            }
            let i = *self.rng.pick(&said);
            let v = self.value(t, 1);
            let ask = match self.rng.below(4) {
                0 => format!("#reduce (types := true) (proofs := true) g{i} {v}"),
                1 => format!("example : g{i} {v} = g{i} {v} := by unfold g{i}; rfl"),
                2 => {
                    let how = [
                        "rfl",
                        "simp [g0, g1, g2, g3, g4]",
                        "decide",
                        "unfold g0 g1",
                        "dsimp only [g0, g1, g2, g3, g4]",
                    ];
                    format!("example : g{i} {v} = {} := by {}", TO[i].2, self.of(&how))
                }
                _ => format!(
                    "run_elab do\n  let e ← Term.elabTerm (← `(g{i} {v})) none\n  Term.synthesizeSyntheticMVarsNoPostponing\n  \
                     let e ← instantiateMVars e\n  let some u ← delta? e | logInfo \"no value\"\n  \
                     logInfo m!\"{{← whnfCore u.headBeta}}|{{← whnf e}}|{{← inferType u}}|{{← inferType (← inferType u)}}\""
                ),
            };
            self.commands.push(Command::Asks(ask));
        }
        // (a matcher's levels show only in what a stuck `match` leaves: asked for at one level and at another, one right behind the other)
        if said.len() > 1 {
            let of = match self.types[t].has_param {
                true => format!("T{t} Nat"),
                false => ty,
            };
            let asked =
                (0..5).map(|_| format!("← `(fun (x : {of}) => g{} x)", self.rng.pick(&said)));
            let asked = asked.collect::<Vec<_>>().join(", ");
            self.commands.push(Command::Asks(format!(
                "set_option pp.universes true in
run_elab do
  for stx in [{asked}] do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    lambdaTelescope (← instantiateMVars e) fun _ b => do
      let some u ← delta? b | logInfo \"no value\"
      match ← reduceMatcher? u.headBeta with
      | .stuck t => logInfo m!\"stuck {{t}}\"
      | .reduced t => logInfo m!\"{{t}}\"
      | _ => logInfo \"neither\""
            )));
        }
    }

    /// A call of the function `f` on closed values, or, if `is_open`, on the variables `x` and `k` in places.
    fn call(&mut self, f: usize, is_open: bool) -> String {
        let (of, more) = (self.functions[f].of, self.functions[f].more.clone());
        let mut s = match is_open && self.one_in(2) {
            true => format!("f{f} x"),
            false => format!("f{f} {}", self.value(of, 1)),
        };
        for m in more {
            let arg = match m == Field::Nat && is_open && self.one_in(2) {
                true => "k".into(),
                false => self.literal(m, 1),
            };
            let _ = write!(s, " {arg}");
        }
        s
    }

    fn tactic(&mut self, f: usize, g: usize) -> String {
        let s = self.of(&[
            "rfl",
            "decide",
            "simp [F]",
            "simp only [F]",
            "dsimp [F]",
            "unfold F; rfl",
            "unfold F; split <;> rfl",
            "rw [F]",
            "simp [F, G]",
            "simp? [F]",
            "unfold F; simp",
            "delta F; rfl",
            "show _ = _; simp only [F]; try omega",
            "first | rfl | decide | simp [F]",
            "fun_cases F <;> simp",
            "grind [F]",
            "exact Eq.refl _",
            "with_unfolding_all rfl",
            "with_reducible rfl",
            "conv => lhs; unfold F",
            "conv => lhs; whnf",
        ]);
        s.replace('F', &format!("f{f}"))
            .replace('G', &format!("f{g}"))
    }

    /// What `Meta` makes of two calls, step by step.
    fn by_hand(&mut self, f: usize, g: usize) -> String {
        let is_one = self.functions[f].of == self.functions[g].of;
        let first = self.call(f, true);
        let second = match is_one {
            true => self.call(g, true),
            false => first.clone(),
        };
        let (ty, n) = (self.type_name(self.functions[f].of), self.rng.below(9));
        format!(
            "run_elab do
  let stx ← `(fun (x : {ty}) (k : Nat) => ({first}, {second}))
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  lambdaTelescope e fun xs b => do
    let_expr Prod.mk _ _ a b := b | logInfo \"no pair\"
    let names : MetaM Name := return (← mkFreshExprMVar (mkConst ``Nat)).mvarId!.name
    logInfo m!\"{{← whnf a}}|{{← whnfCore a}}|{{← withReducible (whnf a)}}|{{← names}}\"
    let some u ← delta? a | logInfo \"no value\"
    let u := u.headBeta
    logInfo m!\"{{← whnfCore u}}|{{← withDefault (whnf u)}}|{{(← reduceMatcher? u) matches .reduced _}}|{{← names}}\"
    logInfo m!\"{{← reduce a}}|{{← names}}\"
    logInfo m!\"{{← isDefEq a b}} {{← isDefEq u a}} {{← withReducible (isDefEq u b)}}|{{← names}}\"
    let v ← mkFreshExprMVar (mkConst ``Nat)
    logInfo m!\"{{← isDefEq (mkNatAdd v (mkNatLit 1)) u}} {{← instantiateMVars v}}|{{← names}}\"
    let us ← lambdaMetaTelescope (← mkLambdaFVars xs u)
    logInfo m!\"{{← whnf us.2.2}}|{{← isDefEq us.2.2 (mkNatLit {n})}}|{{← us.1.mapM instantiateMVars}}|{{← names}}\"
    logInfo m!\"{{← inferType u}}|{{← isTypeCorrect u}}|{{← names}}\""
        )
    }

    fn a_question(&mut self, number: usize) {
        let (f, g) = (
            self.rng.below(self.functions.len()),
            self.rng.below(self.functions.len()),
        );
        let (of, n) = (self.functions[f].of, self.rng.below(9));
        let ty = self.type_name(of);
        let on_x = |this: &mut Gen| {
            let more = this.functions[f].more.clone();
            let args = more.into_iter().map(|m| format!(" {}", this.literal(m, 1)));
            format!("f{f} x{}", args.collect::<String>())
        };
        let mut s = String::new();
        if self.one_in(7) {
            s = self.of(&[
                "set_option maxRecDepth 200 in\n",
                "set_option smartUnfolding false in\n",
                "set_option pp.explicit true in\n",
                "set_option pp.match false in\n",
                "set_option diagnostics true in\nset_option diagnostics.threshold 0 in\n",
            ]);
        }
        s += &match self.rng.below(12) {
            0 | 1 => {
                let (call, how) = (self.call(f, false), self.tactic(f, g));
                format!("example : {call} = {n} := by {how}")
            }
            2 => {
                let call = self.call(f, false);
                format!("#reduce {call}")
            }
            3 | 4 => {
                let (call, how) = (self.call(f, true), self.tactic(f, g));
                format!("example (x : {ty}) (k : Nat) : {call} = {n} := by {how}")
            }
            5 => {
                let (call, how) = (on_x(self), self.tactic(f, f));
                format!("example (x : {ty}) : {call} = {call} + 0 := by cases x <;> {how}")
            }
            6 => {
                let call = on_x(self);
                format!(
                    "theorem th{number} (x : {ty}) (h : {call} = {n}) : {call} < {} := by\n  unfold f{f} at h ⊢\n  split at h <;> simp_all",
                    n + 1
                )
            }
            7 => {
                let (a, b) = (self.value(of, 1), self.value(of, 1));
                let how = ["simp", "decide", "intro h; cases h", "nofun", "injections"];
                format!("example : {a} ≠ {b} := by {}", self.of(&how))
            }
            8 => {
                let of_f = [
                    "#print F",
                    "#check @F.match_1",
                    "#check @F.eq_1",
                    "#print axioms F",
                    "#check @F.fun_cases",
                ];
                self.of(&of_f).replace('F', &format!("f{f}"))
            }
            _ => self.by_hand(f, g),
        };
        self.commands.push(Command::Asks(s));
    }

    /// The commands of a program.
    fn commands(rng: Random) -> Vec<Command> {
        let mut g = Gen {
            rng,
            types: Vec::new(),
            functions: Vec::new(),
            commands: Vec::new(),
        };
        for _ in 0..1 + g.rng.below(2) {
            g.a_type();
        }
        for _ in 0..1 + g.rng.below(3) {
            g.a_function();
        }
        if g.one_in(2) {
            g.a_family();
        }
        if g.one_in(2) {
            g.at_several_levels();
        }
        (0..14).for_each(|i| g.a_question(i));
        g.commands
    }
}

/// `c` with other numbers in its values, if it's a function, and half of the time with some alternatives in other places (then its matcher looks
/// the same from outside and chooses otherwise), else without some of them.
fn nearly(rng: &mut Random, c: &Command) -> Command {
    let Command::Function(head, alternatives) = c else {
        return match c {
            Command::Asks(s) => Command::Asks(s.clone()),
            c => Command::Declares(c.text()),
        };
    };
    let mut all = alternatives.clone();
    let last = all.pop();
    match rng.chance(1, 2) && !all.is_empty() {
        true => {
            for _ in 0..1 + rng.below(4) {
                let (i, j) = (rng.below(all.len()), rng.below(all.len()));
                all.swap(i, j);
            }
        }
        false => all.retain(|_| !rng.chance(1, 6)),
    }
    all.extend(last);
    for (_, value) in &mut all {
        let mut before = ' ';
        let digit = |c: char| {
            // (no digit of a name)
            let is_number = c.is_ascii_digit() && !before.is_alphanumeric();
            before = c;
            match is_number && rng.chance(1, 4) {
                true => char::from(b'0' + rng.below(9_u8)),
                false => c,
            }
        };
        *value = value.chars().map(digit).collect();
    }
    Command::Function(head.clone(), all)
}

/// Two programs in two branches of one environment, a command of the one or of the other at a time, each after the last one of its branch or
/// now and then after an older one.
fn two_branches(mut rng: Random) -> String {
    let one = Gen::commands(Random::new(rng.bits()));
    let two = match rng.chance(1, 4) {
        true => Gen::commands(Random::new(rng.bits())),
        false => one.iter().map(|c| nearly(&mut rng, c)).collect(),
    };
    let mut s = HEAD.to_owned();
    if rng.chance(1, 2) {
        s.push_str("set_option Elab.async false\n");
    }
    s.push_str(
        "def step (envs : Array Environment) (after : Nat) (s : String) : Command.CommandElabM (Array Environment) := do
  let some env := envs[after]? | return envs
  setEnv env
  match Parser.runParserCategory env `command s \"<step>\" with
  | .error e => logInfo m!\"no command: {e}\"; return envs.push env
  | .ok stx =>
    try Command.elabCommand stx catch e => logInfo e.toMessageData
    return envs.push (← getEnv)
run_cmd do
  let start ← getEnv
  let mut envs := #[start]
",
    );
    // the environments of each branch, by their numbers, and what is still to come
    let mut branches = [vec![0], vec![0]];
    let mut rest = [one.iter(), two.iter()];
    let mut steps = 0;
    let mut step = |after: usize, c: &Command| {
        let _ = writeln!(s, "  envs ← step envs {after} r####\"{}\"####", c.text());
        steps += 1;
        steps
    };
    loop {
        let b = match (rest[0].len(), rest[1].len()) {
            (_, 0) => 0,
            (0, _) => 1,
            _ => rng.below(2),
        };
        let Some(c) = rest[b].next() else { break };
        let env = step(branches[b].last().copied().unwrap_or(0), c);
        if !matches!(c, Command::Asks(_)) {
            branches[b].push(env);
            if branches[b].len() > 3 && rng.chance(1, 12) {
                branches[b].pop();
            }
        } else if rng.chance(1, 2) {
            // the same question in the other branch, or in an older environment of it
            let other = *rng.pick(&branches[1 - b]);
            step(other, c);
        }
    }
    s.push_str("  setEnv start\n");
    s
}

/// Program `i` of the corpus.
fn program(seed: u64, i: usize) -> String {
    let rng = Random::of_case(seed, i as u64);
    if i.is_multiple_of(TWO_IN) {
        return two_branches(rng);
    }
    let mut s = HEAD.to_owned();
    for c in Gen::commands(rng) {
        let _ = writeln!(s, "{}", c.text());
    }
    s
}

pub struct MatchFuzz;

impl Corpus for MatchFuzz {
    fn name(&self) -> &'static str {
        "match-fuzz"
    }

    fn description(&self) -> &'static str {
        "generated programs about functions by `match` on types of many constructors (spec 027 FR115): output compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let seed = opts.seed.unwrap_or(SEED);
        let root = crate::corpus::dir_of_seed(ctx, "match-fuzz", seed)?;
        let mut items = vec![];
        for i in 0..PROGRAMS {
            let file = format!("M{i:03}.lean");
            let id = format!("match-fuzz/{file}");
            if !opts.selects(&id) {
                continue;
            }
            // One directory a program: each side runs in a fresh copy of it.
            let dir = root.join(format!("M{i:03}"));
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = dir.join(&file);
            std::fs::write(&path, program(seed, i))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec![file],
                    },
                    expect: vec![],
                    output: OutputMode::Exact,
                    inputs: vec![path],
                    timeout: Duration::from_secs(300),
                }),
                cost: 10.0,
                serial: false,
            });
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{PROGRAMS} programs from seed {seed} under {}: each run as `lean F.lean`, output compared",
                root.display()
            )],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR115: a seed's programs are the same on every run, and differ from each other and from another seed's; there are wide matches
    /// among them, and two branches.
    #[test]
    fn a_seeds_matches_are_the_same_on_every_run() {
        assert_eq!(program(SEED, 7), program(SEED, 7));
        assert_ne!(program(SEED, 7), program(SEED + 1, 7));
        let all: std::collections::HashSet<String> =
            (0..PROGRAMS).map(|i| program(SEED, i)).collect();
        assert_eq!(all.len(), PROGRAMS);
        assert!(all.iter().any(|p| p.contains("run_cmd do")));
        let is_wide = |p: &String| {
            p.split("\ndef ")
                .any(|d| d.lines().filter(|l| l.starts_with("  | ")).count() > 30)
        };
        assert!(all.iter().filter(|p| is_wide(p)).count() > PROGRAMS / 10);
    }
}
