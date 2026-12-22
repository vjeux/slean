//! `elab-fuzz` (spec 027 FR38): small Lean programs, generated from a seed, that combine the
//! corners where Stage 4c's native elaborator and Lean's own elaborator part most easily: the
//! module system's `private` and `public` declarations, universe `max`es and auto-bound implicits,
//! `binop%`/`binrel%` trees with coercions, named instance arguments (`(inst := _)`), `OfNat`
//! literals under binders, structure eta (`etaStruct`), terms that carry metadata (`have`, `show`,
//! `by`, `‹_›`), nested `fun`/`∀`/`let`, dot notation and pipelines, anonymous constructors and
//! structure instances, and the info trees and fully explicit printing of what they elaborate to.
//! Each program runs as `lean -o F.olean F.lean` on both sides (as `slean-tests` does): exit
//! status, output and the .olean's bytes (its declarations, `extraModUses` among its extension
//! entries) compared. Ill-typed programs are as useful as well-typed ones: their errors must be
//! Lean's too.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use std::fmt::Write as _;
use std::time::Duration;

/// How many programs the corpus generates.
const PROGRAMS: usize = 600;

/// The seed when none is given (`--seed`; each post-merge cycle gives a new one, spec 004 FR82).
const SEED: u64 = 0x5eed_0e1a_b0c4_2026;

/// A small deterministic generator (xorshift64*).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len())]
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// What a program declares as it is generated: fresh names, and whether it is a module.
struct Gen {
    rng: Rng,
    next_name: usize,
    module: bool,
    out: String,
}

impl Gen {
    fn fresh(&mut self, base: &str) -> String {
        self.next_name += 1;
        format!("{base}{}", self.next_name)
    }

    fn num(&mut self) -> usize {
        *[0, 1, 2, 3, 5, 7, 10, 255, 256, 1000]
            .get(self.rng.below(10))
            .unwrap()
    }

    /// A command, sometimes under options that print more of what it elaborated to.
    fn cmd(&mut self, c: &str) {
        let r = self.rng.below(100);
        let prefix = if r < 8 {
            "set_option trace.Elab.info true in\n"
        } else if r < 20 {
            "set_option pp.all true in\n"
        } else if r < 28 {
            "set_option pp.universes true in\n"
        } else if r < 32 {
            "set_option pp.mvars.anonymous false in\n"
        } else {
            ""
        };
        let _ = writeln!(self.out, "{prefix}{c}");
    }

    /// A declaration modifier: in a module, its visibility.
    fn vis(&mut self) -> &'static str {
        if self.module {
            *["public ", "private ", "", "@[expose] public "]
                .get(self.rng.below(4))
                .unwrap()
        } else {
            *["", "", "private ", "protected "]
                .get(self.rng.below(4))
                .unwrap()
        }
    }

    /// An arithmetic term over `n : Nat`, `i : Int` and `k : Fin 5`, with literals: a `binop%`
    /// tree whose leaves need coercions.
    fn arith(&mut self, depth: usize) -> String {
        if depth == 0 || self.rng.chance(30) {
            let lit = self.num().to_string();
            return self
                .rng
                .pick(&[
                    "n",
                    "i",
                    "k",
                    "n.succ",
                    "(n : Int)",
                    "(2 : Int)",
                    "k.val",
                    &lit,
                ])
                .to_string();
        }
        let op = self.rng.pick(&["+", "-", "*", "/", "%", "^"]);
        let (a, b) = (self.arith(depth - 1), self.arith(depth - 1));
        if op == "^" {
            return format!("({a} ^ {})", self.num() % 4);
        }
        format!("({a} {op} {b})")
    }

    fn rel(&mut self) -> &'static str {
        self.rng.pick(&["=", "≠", "<", "≤", ">", "≥"])
    }

    fn frag_binop(&mut self) {
        let lhs = self.arith(3);
        let rhs = self.arith(2);
        let rel = self.rel();
        let t = self.fresh("t");
        match self.rng.below(4) {
            0 => self.cmd(&format!("#check fun (n : Nat) (i : Int) (k : Fin 5) => {lhs} {rel} {rhs}")),
            1 => {
                let v = self.vis();
                self.cmd(&format!(
                    "{v}theorem {t} (n : Nat) (i : Int) (k : Fin 5) : {lhs} {rel} {rhs} := by sorry"
                ))
            }
            2 => self.cmd(&format!(
                "example (n : Nat) (i : Int) (k : Fin 5) (h : {lhs} {rel} {rhs}) : {rhs} {rel} {lhs} ∨ True := Or.inr trivial"
            )),
            _ => self.cmd(&format!("#check ∀ (n : Nat) (i : Int) (k : Fin 5), {lhs} {rel} {rhs} → n ≤ n")),
        }
    }

    fn frag_universes(&mut self) {
        let f = self.fresh("F");
        let v = self.vis();
        match self.rng.below(5) {
            0 => {
                self.cmd(&format!(
                    "{v}def {f}.{{u, v}} (α : Sort u) (β : Sort v) : Sort (max 1 u v) := PProd α β"
                ));
                self.cmd(&format!("#check @{f}"));
            }
            1 => {
                self.cmd(&format!(
                    "{v}theorem {f} (x : α) (y : β) : (x, y).1 = x := rfl"
                ));
                self.cmd(&format!("#check @{f}"));
            }
            2 => {
                self.cmd(&format!(
                    "{v}structure {f} (α : Type u) (β : Type v) where\n  a : α\n  b : List β"
                ));
                self.cmd(&format!("#check @{f}.mk"));
                self.cmd(&format!("#check ({{ a := 1, b := [2] }} : {f} Nat Nat)"));
            }
            3 => {
                self.cmd(&format!(
                    "{v}def {f} (xs : List α) (g : α → β) : List (α × β) := xs.map fun x => (x, g x)"
                ));
                self.cmd(&format!("#check {f} [1, 2] (· + 1)"));
            }
            _ => {
                let lvl = self.rng.pick(&[
                    "max u v",
                    "imax u v",
                    "max (u+1) v",
                    "max 1 (imax v u)",
                    "u",
                ]);
                self.cmd(&format!(
                    "universe u v in\n#check (Sort ({lvl}) → Sort (max u v))"
                ));
            }
        }
    }

    fn frag_named_inst(&mut self) {
        let f = self.fresh("g");
        let n = self.num();
        match self.rng.below(5) {
            0 => self.cmd("example : (@inferInstance (Inhabited Nat) _).default = 0 := rfl"),
            1 => self.cmd(&format!("#check (Add.add (self := ⟨Nat.mul⟩) {n} 2)")),
            2 => {
                let v = self.vis();
                self.cmd(&format!("{v}def {f} [inst : Add α] (x : α) : α := x + x"));
                self.cmd(&format!("#check {f} (inst := ⟨Nat.mul⟩) {n}"));
                self.cmd(&format!("#eval {f} (inst := ⟨Nat.mul⟩) {n}"));
            }
            3 => self.cmd(&format!("#check @HAdd.hAdd Nat Nat Nat instHAdd {n} 2")),
            _ => self.cmd(&format!(
                "example : Nat.add_comm (n := {n}) (m := 2) = Nat.add_comm {n} 2 := rfl"
            )),
        }
    }

    fn frag_ofnat(&mut self) {
        let n = self.num();
        match self.rng.below(6) {
            0 => self.cmd(&format!("#check fun (x : Int) => x + {n}")),
            1 => self.cmd(&format!("#check (fun x => x * {n} : Fin 7 → Fin 7)")),
            2 => self.cmd(&format!(
                "example : (fun (x : UInt8) => x + {n}) 10 = 10 + {n} := by decide"
            )),
            3 => self.cmd(&format!(
                "#check fun {{α}} [OfNat α {n}] [Add α] (x : α) => x + {n}"
            )),
            4 => self.cmd(&format!("#check let k := {n}; fun (y : Nat) => y + k")),
            _ => self.cmd(&format!("#eval (fun (x : Fin 3) => x + {n}) 2")),
        }
    }

    /// Instances and coercions the elaborator works out later: literals of a type not yet known
    /// (default instances), failing instances, coercions inside operator trees, `·` functions.
    fn frag_pending(&mut self) {
        let n = self.num();
        let d = self.fresh("d");
        match self.rng.below(20) {
            0 => self.cmd(&format!("#check fun x => x + {n}")),
            1 => self.cmd(&format!("example := (fun x => x * {n}) 3")),
            2 => self.cmd(&format!("#check ({n} : _) + 3")),
            3 => self.cmd(&format!("#check ({n} : String)")),
            4 => self.cmd(&format!("example : String := {n} + 2")),
            5 => self.cmd("#check fun (b : Bool) => b + 1"),
            6 => self.cmd("#check fun (n : Nat) (i : Int) => n + i"),
            7 => self.cmd(&format!("#check fun (n : Nat) (i : Int) => i + n * {n}")),
            8 => self.cmd("#check fun (a : Nat) (b : Fin 3) => a + b"),
            9 => {
                self.cmd(&format!("def {d} := let y := {n}; y + 1"));
                self.cmd(&format!("#eval {d}"));
            }
            10 => self.cmd("#check fun (f : Nat → Int) (m : Nat) => f m + m"),
            11 => self.cmd("#check fun {α} [Inhabited α] (xs : List α) => xs.headD default"),
            12 => self.cmd(&format!("#eval (2 : Nat) ^ {} + (3 : Int)", n % 4)),
            13 => self.cmd(&format!(
                "#check fun x : Nat => (x, x + {n}, (x : Int) - {n})"
            )),
            14 => self.cmd(&format!("#check fun (x : Float) => x + {n}")),
            15 => self.cmd(&format!("#check fun (s : String) => s ++ toString {n}")),
            16 => self.cmd(&format!("#check [1, 2, {n}].map (· + 1)")),
            17 => self.cmd("#check fun x y => x + y = y + x"),
            18 => self.cmd(&format!(
                "example : ∃ x, x + {n} = {n} + x := ⟨0, by omega⟩"
            )),
            _ => self.cmd(&format!(
                "#check fun (x : Int) (h : x > {n}) => (x.toNat, h)"
            )),
        }
    }

    fn frag_eta(&mut self) {
        match self.rng.below(4) {
            0 => self.cmd("example (p : Nat × Nat) : p = (p.1, p.2) := rfl"),
            1 => self.cmd(
                "example (p : Nat × Nat) : (p.1, p.2) = p := by simp (config := { etaStruct := .none }) only []",
            ),
            2 => self.cmd("example (p : Nat × Int) : ⟨p.fst, p.snd⟩ = p := rfl"),
            _ => {
                let s = self.fresh("S");
                self.cmd(&format!("structure {s} where\n  x : Nat\n  y : Bool"));
                self.cmd(&format!("example (a : {s}) : a = {{ x := a.x, y := a.y }} := rfl"));
            }
        }
    }

    fn frag_mdata(&mut self) {
        let n = self.num();
        match self.rng.below(6) {
            0 => self.cmd(&format!("#check (have h : {n} = {n} := rfl; h)")),
            1 => self.cmd(&format!("#check (show Nat from {n})")),
            2 => self.cmd(&format!("#check ((by exact {n}) : Nat)")),
            3 => self.cmd(&format!(
                "example (h : {n} = {n}) : {n} = {n} := ‹{n} = {n}›"
            )),
            4 => self.cmd(&format!("#check (id <| by exact {n} : Nat)")),
            _ => self.cmd(&format!("#check fun (x : Nat) => (x : Nat) + (· + {n}) x")),
        }
    }

    fn frag_binders(&mut self) {
        let f = self.fresh("h");
        let v = self.vis();
        match self.rng.below(4) {
            0 => self.cmd(
                "#check fun (x : Nat) (y : Fin (x+1)) => let z := y.val; ∀ w : Fin (z+1), w.val ≤ z",
            ),
            1 => self.cmd(&format!(
                "{v}def {f} : ∀ (n : Nat), ∃ m, m = n := fun n => ⟨n, rfl⟩"
            )),
            2 => self.cmd("#check ∀ {α : Type} (xs : List α), ∃ ys, ys ++ xs = xs"),
            _ => self.cmd(&format!(
                "{v}def {f} (n : Nat) : Nat :=\n  let a := n + 1\n  let b := fun (m : Nat) => m * a\n  have c : a = n + 1 := rfl\n  b (a + 2)"
            )),
        }
    }

    fn frag_dot(&mut self) {
        match self.rng.below(5) {
            0 => self.cmd("#check fun (xs : List Nat) => xs.length.succ"),
            1 => self.cmd("#check (·.1) (1, 2)"),
            2 => self.cmd("#check fun (p : Nat × Int) => p.2 + p.1"),
            3 => self.cmd("#check (fun (xs : List Nat) => xs |>.map (· + 1) |>.length)"),
            _ => self.cmd("#check fun (s : String) => s.length + s.toList.length"),
        }
    }

    fn frag_ctor(&mut self) {
        let n = self.num();
        match self.rng.below(4) {
            0 => self.cmd(&format!("#check (⟨{n}, 2⟩ : Nat × Nat)")),
            1 => self.cmd(&format!(
                "#check {{ fst := {n}, snd := (2 : Int) : Nat × Int }}"
            )),
            2 => self.cmd(&format!(
                "#check fun (p : Nat × Nat) => {{ p with fst := {n} }}"
            )),
            _ => self.cmd(&format!(
                "#check (⟨{n}, by decide⟩ : {{ m : Nat // m < 2000 }})"
            )),
        }
    }

    fn frag_explicit(&mut self) {
        match self.rng.below(4) {
            0 => self.cmd("#check @id.{1}"),
            1 => self.cmd("#check (List.nil : List Nat)"),
            2 => self.cmd("#check @List.map Nat Nat (· + 1)"),
            _ => self.cmd("#check (@Prod.mk.{0, 0} Nat Nat 1 2).1"),
        }
    }

    /// A private declaration read from public ones: `backward.privateInPublic` (and its `.warn`)
    /// at the declaration or the use, exposed bodies, abbreviations, theorem statements, instance
    /// bodies and a private method in dot notation, each resolved by `resolveName` and its
    /// `checkPrivateInPublic` (an error, a warning, or neither).
    fn frag_private_public(&mut self) {
        let (p, q, st) = (self.fresh("pp"), self.fresh("pp"), self.fresh("PP"));
        let n = self.num();
        let module = self.module;
        let public = |m: &str| if module { m.to_string() } else { String::new() };
        let at_use = self.rng.pick(&[
            "",
            "set_option backward.privateInPublic true in\n",
            "set_option backward.privateInPublic true in\nset_option backward.privateInPublic.warn false in\n",
        ]);
        let at_decl = self
            .rng
            .pick(&["", "set_option backward.privateInPublic true in\n"]);
        let (exposed, plain) = (public("@[expose] public "), public("public "));
        match self.rng.below(4) {
            0 => {
                self.cmd(&format!(
                    "{at_decl}private theorem {p} (x : Nat) : x + 0 = x := by simp"
                ));
                match self.rng.below(3) {
                    0 => self.cmd(&format!("{at_use}{plain}theorem {q} : 1 + 0 = 1 := {p} 1")),
                    1 => self.cmd(&format!("{at_use}{exposed}def {q} : 1 + 0 = 1 := {p} 1")),
                    _ => self.cmd(&format!(
                        "{at_use}{plain}theorem {q} : 1 + 0 = 1 := by exact {p} 1"
                    )),
                }
            }
            1 | 2 => {
                let (decl, term) = if self.rng.chance(50) {
                    (format!("private def {p} : Nat := {n}"), p.clone())
                } else {
                    (
                        format!("private def {p} (x : Nat) : Nat := x * {n}"),
                        format!("{p} 2"),
                    )
                };
                self.cmd(&format!("{at_decl}{decl}"));
                match self.rng.below(6) {
                    0 => self.cmd(&format!("{at_use}{exposed}def {q} := {term}")),
                    1 => self.cmd(&format!("{at_use}{plain}def {q} := {term}")),
                    2 => self.cmd(&format!("{at_use}{plain}abbrev {q} := {term}")),
                    3 => self.cmd(&format!(
                        "{at_use}{plain}theorem {q} : {term} = {term} := rfl"
                    )),
                    4 => self.cmd(&format!(
                        "{at_use}instance {q} : Inhabited Nat := ⟨{term} + 1⟩"
                    )),
                    _ => self.cmd(&format!(
                        "{at_use}{exposed}def {q} : Nat → Nat := fun y => y + {term}"
                    )),
                }
            }
            _ => {
                self.cmd(&format!("{plain}structure {st} where\n  x : Nat"));
                self.cmd(&format!(
                    "{at_decl}private def {st}.dbl (s : {st}) : Nat := s.x * {n}"
                ));
                match self.rng.below(3) {
                    0 => self.cmd(&format!(
                        "{at_use}{exposed}def {q} (s : {st}) : Nat := s.dbl"
                    )),
                    1 => self.cmd(&format!(
                        "{at_use}{plain}def {q} (s : {st}) : Nat := s.dbl + 1"
                    )),
                    _ => self.cmd(&format!(
                        "{at_use}{exposed}def {q} (s : {st}) : Nat := (s.dbl, s.x).1"
                    )),
                }
            }
        }
    }

    fn frag_module_decls(&mut self) {
        let (f, g, t) = (self.fresh("m"), self.fresh("m"), self.fresh("m"));
        let n = self.num();
        let (vf, vg, vt) = (self.vis(), self.vis(), self.vis());
        self.cmd(&format!("{vf}def {f} : Nat := {n}"));
        self.cmd(&format!("{vg}def {g} (x : Nat) : Nat := x + {f}"));
        self.cmd(&format!("{vt}theorem {t} : {g} 0 = {f} := by simp [{g}]"));
    }
}

/// Program `i` of the corpus.
fn program(seed: u64, i: usize) -> String {
    let mut g = Gen {
        rng: Rng((seed ^ (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) << 1 | 1),
        next_name: 0,
        module: false,
        out: String::new(),
    };
    g.module = g.rng.chance(25);
    if g.module {
        g.out.push_str("module\n\n");
        if g.rng.chance(50) {
            g.out.push_str("public section\n\n");
        }
    }
    let frags = 3 + g.rng.below(4);
    for _ in 0..frags {
        match g.rng.below(13) {
            0 => g.frag_binop(),
            1 => g.frag_universes(),
            2 => g.frag_named_inst(),
            3 => g.frag_ofnat(),
            4 => g.frag_eta(),
            5 => g.frag_mdata(),
            6 => g.frag_binders(),
            7 => g.frag_dot(),
            8 => g.frag_ctor(),
            9 => g.frag_explicit(),
            10 => g.frag_pending(),
            11 => g.frag_private_public(),
            _ => g.frag_module_decls(),
        }
    }
    if g.out.contains("public section") {
        g.out.push_str("\nend\n");
    }
    g.out
}

pub struct ElabFuzz;

impl Corpus for ElabFuzz {
    fn name(&self) -> &'static str {
        "elab-fuzz"
    }

    fn description(&self) -> &'static str {
        "generated programs combining the elaborator's corners (spec 027 FR38): output and .olean compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = ctx.work.join("elab-fuzz");
        let seed = opts.seed.unwrap_or(SEED);
        let mut items = vec![];
        for i in 0..PROGRAMS {
            let stem = format!("F{i:04}");
            let id = format!("elab-fuzz/{stem}.lean");
            if !opts.selects(&id) {
                continue;
            }
            // One directory a program: each side runs in a fresh copy of it.
            let dir = root.join(&stem);
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let file = format!("{stem}.lean");
            let path = dir.join(&file);
            let text = program(seed, i);
            if std::fs::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
                std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
            }
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec!["-o".into(), format!("{stem}.olean"), file],
                    },
                    expect: vec![],
                    output: OutputMode::Exact,
                    inputs: vec![path],
                    timeout: Duration::from_secs(120),
                }),
                cost: 2.0,
                serial: false,
            });
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{PROGRAMS} programs from seed {seed} under {}: each run as `lean -o F.olean F.lean`, output and .olean bytes compared",
                root.display()
            )],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR38: a seed's programs are the same on every run, and differ from each other and from
    /// another seed's.
    #[test]
    fn the_generated_programs_are_fixed_and_distinct() {
        assert_eq!(program(SEED, 7), program(SEED, 7));
        assert_ne!(program(SEED, 7), program(SEED + 1, 7));
        let all: std::collections::HashSet<String> =
            (0..PROGRAMS).map(|i| program(SEED, i)).collect();
        assert!(all.len() > PROGRAMS * 9 / 10);
        assert!(all.iter().any(|p| p.starts_with("module")));
        assert!(
            all.iter()
                .any(|p| p.starts_with("module") && p.contains("backward.privateInPublic"))
        );
    }
}
