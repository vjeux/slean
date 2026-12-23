//! spec 015 FR82: what a module's native code does as it is loaded, in its order.
//!
//! Lean's C backend gives a module one initializer for each of its phases (`EmitC.emitInitFn`): in
//! the order the module's declarations were compiled, it runs the `[builtin_init]` and `[init]` ones
//! and computes the constants, but closed terms, which are computed when first used. Its C says that
//! order ([`in_c`]). The module's other files keep hints of it: the declarations of an attribute as it
//! was applied to them, and where each starts in the source. The order of compilation can be another
//! (`where`, `mutual`, an attribute applied later), so they are taken only where they agree and
//! nothing else could show ([`listed`]); otherwise the module's C is needed, never a guess: a program
//! run in an order that is only likely computes other values than Lean's.

use std::sync::Arc;

use crate::code::{FxMap, FxSet};
use crate::decode::{Decoder, View};
use crate::name::{Comp, Name};
use crate::types::{Decl, Expr, Instr, IrType, Terminal};

/// Where a declaration starts in its module's source: line and column.
pub type Place = (usize, usize);

/// Where the declarations of a module start, of those that have a place in its source.
pub type Places = FxMap<Name, Place>;

/// A declaration with an `[init]` or `[builtin_init]` attribute, the action that gives its value
/// (anonymous when it is an `IO Unit` action itself), and whether it is a `[builtin_init]` one.
pub type Init = (Name, Name, bool);

/// What a module's initializer does.
#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    /// Runs the action `by`, and sets the constant `decl` to its result; `by` is anonymous when `decl`
    /// is the action.
    Run { decl: Name, by: Name },
    /// Computes the constant.
    Compute(Name),
}

/// The declaration and its place that the entry `o` of `Lean.declRangeExt` holds:
/// `(name, { range := { pos := { line, column }, .. }, .. })`.
pub fn entry_place<V: View>(o: V, dec: &mut Decoder) -> crate::decode::Result<(Name, Place)> {
    let pos = o.field(1)?.field(0)?.field(0)?;
    Ok((
        dec.name(o.field(0)?)?,
        (pos.field(0)?.unbox(), pos.field(1)?.unbox()),
    ))
}

/// What a step of an initializer in C does, in C names.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CStep<'a> {
    /// `res = by();`, and `decl` set to the result.
    Set { decl: &'a str, by: &'a str },
    /// `res = action();`, its result dropped.
    Do(&'a str),
    /// `c = _init_c();`.
    Compute(&'a str),
}

/// Whether the C `c` of a module defines the initializer `init`.
pub fn has_initializer(c: &str, init: &str) -> bool {
    c.contains(&head(init))
}

/// How the definition of the initializer `init` begins in C.
fn head(init: &str) -> String {
    format!("LEAN_EXPORT lean_object* {init}(uint8_t builtin) {{\n")
}

/// The steps of the initializer `init` in the C `c` of its module, as Lean's C backend (or slean's
/// port of it) writes it. A line it does not know is an error: it could be a step.
pub fn in_c<'a>(c: &'a str, init: &str) -> Result<Vec<CStep<'a>>, String> {
    let head = head(init);
    let body = (c.rfind(&head))
        .map(|at| &c[at + head.len()..])
        .and_then(|b| b.split_once("\n}\n").map(|(b, _)| b))
        .ok_or_else(|| format!("its C has no `{init}`"))?;
    let mut steps = Vec::new();
    // The action whose result `res` holds.
    let mut ran: Option<&str> = None;
    for line in body.lines() {
        let line = line.trim();
        // What the line before began ends here: its result goes to a constant, or is dropped.
        if let Some((decl, rest)) = line.split_once(" = ")
            && rest.contains("lean_io_result_get_value(res)")
        {
            let by = (ran.take()).ok_or_else(|| format!("its C sets `{decl}` from no action"))?;
            steps.push(CStep::Set { decl, by });
            continue;
        }
        match line {
            "lean_dec_ref(res);" => steps.extend(ran.take().map(CStep::Do)),
            "lean_object * res;" | "return lean_io_result_mk_ok(lean_box(0));" => {}
            "if (lean_io_result_is_error(res)) return res;" => {}
            // (whole lines: a constant can have any C name)
            "lean_initialize();" | "lean_initialize_runtime_module();" => {}
            _ if line.starts_with("lean_mark_persistent(") || is_flag(line) => {}
            _ => match line.split_once(" = ") {
                // (an import's initializer)
                Some(("res", call)) if call.ends_with("(builtin);") => ran = None,
                Some(("res", call)) if call.ends_with("();") => ran = call.strip_suffix("();"),
                Some((c, call)) if call == format!("_init_{c}();") => {
                    steps.push(CStep::Compute(c));
                }
                _ => return Err(format!("its C has `{line}` in `{init}`")),
            },
        }
    }
    Ok(steps)
}

/// Whether `line` asks or sets the flag that says the module's initializer ran.
fn is_flag(line: &str) -> bool {
    let asked = line
        .strip_prefix("if (")
        .and_then(|l| l.strip_suffix(") return lean_io_result_mk_ok(lean_box(0));"));
    let flag = asked.or_else(|| line.strip_suffix(" = true;"));
    [
        "_G_initialized",
        "_G_runtime_initialized",
        "_G_meta_initialized",
    ]
    .map(Some)
    .contains(&flag)
}

/// The constants that the C `c` of a module defines as data, made of literals alone (Lean's
/// `SimpleGroundExpr`): no initializer computes them. (A closed term's are `static`.)
pub fn data_in_c(c: &str) -> FxSet<&str> {
    let defined = (c.lines()).filter_map(|l| l.strip_prefix("LEAN_EXPORT const lean_object* "));
    let names = defined.filter_map(|l| l.split_once(" = ").map(|(name, _)| name));
    names.collect()
}

/// The steps `steps` in Lean's names; `decl`: the module's declaration a C name stands for; `by`: what its
/// attribute says initializes a declaration, which can be a function of another module.
pub fn named(
    steps: &[CStep<'_>],
    decl: &dyn Fn(&str) -> Option<Name>,
    by: &dyn Fn(&Name) -> Option<Name>,
) -> Result<Vec<Step>, String> {
    let decl = |s: &str| decl(s).ok_or_else(|| format!("its C names `{s}`, no declaration of it"));
    let step = |s: &CStep<'_>| {
        Ok(match s {
            CStep::Set { decl: d, by: c } => {
                let d = decl(d)?;
                let by = by(&d).map_or_else(|| decl(c), Ok)?;
                Step::Run { decl: d, by }
            }
            CStep::Do(action) => Step::Run {
                decl: decl(action)?,
                by: Name::anonymous(),
            },
            CStep::Compute(c) => Step::Compute(decl(c)?),
        })
    };
    steps.iter().map(step).collect()
}

/// The steps of a module's initializer without its C: its `[init]` or `[builtin_init]` declarations
/// `inits`, in their attribute's order, then its constants `consts`. An error when its files do not
/// prove that this shows the same as Lean's order:
/// - the declarations are of both attributes, whose lists do not say how they mix;
/// - one is listed after another and written before it (`at`: where they start), or has no place, as when
///   a program gave it the attribute;
/// - a constant's value is taken from the world (`impure`), and there is another step.
pub fn listed(
    inits: &[&Init],
    consts: Vec<Name>,
    at: &Places,
    impure: &dyn Fn(&Name) -> bool,
) -> Result<Vec<Step>, String> {
    let open = |why: String| {
        Err(format!(
            "its files do not say the order it initializes in: {why}"
        ))
    };
    if let [a, .., b] = inits
        && a.2 != b.2
    {
        return open(format!("`{}` and `{}` have different attributes", a.0, b.0));
    }
    let mut last: Option<(&Name, Place)> = None;
    for w in inits {
        let (d, place) = match placed(w, at) {
            Some(p) => (&w.0, p),
            None if registers(&w.0).is_some() => continue,
            None => return open(format!("`{}` has no place in the source", w.0)),
        };
        if let Some((before, from)) = last
            && place < from
            && !numbered_after(before, d)
        {
            return open(format!(
                "`{d}` is initialized after `{before}` and written before it"
            ));
        }
        last = Some((d, place.max(last.map_or((0, 0), |l| l.1))));
    }
    if inits.len() + consts.len() > 1
        && let Some(c) = consts.iter().find(|c| impure(c))
    {
        return open(format!("`{c}` depends on when it is computed"));
    }
    let run = |(decl, by, _): &&Init| Step::Run {
        decl: decl.clone(),
        by: by.clone(),
    };
    Ok((inits.iter().map(run))
        .chain(consts.into_iter().map(Step::Compute))
        .collect())
}

/// Whether computing the constant `c` can take a value from the world, or change it: then its value
/// depends on when it is computed. Only `unsafe` code runs an effect outside `IO` and `ST`: through
/// one of Lean's `unsafeIO` functions, or, when the compiler has inlined it, by a call that takes the
/// world in a function that is given none. `decl`: a declaration's code; `package`: whether it is a
/// package's (Lean's own functions are pure). A closure counts as run.
pub fn impure(
    c: &Name,
    decl: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    package: &dyn Fn(&Decl) -> bool,
) -> bool {
    let takes_world = |d: &Decl| d.params().iter().any(|p| p.ty == IrType::Void);
    let mut seen: FxSet<Name> = std::iter::once(c.clone()).collect();
    let mut todo = vec![c.clone()];
    while let Some(f) = todo.pop() {
        let Some(d) = decl(&f) else { return true };
        let Decl::Fdecl { body, .. } = &*d else {
            return true;
        };
        let pure = !takes_world(&d);
        let mut bodies = vec![body];
        while let Some(b) = bodies.pop() {
            for i in &b.instrs {
                let (g, call) = match i {
                    Instr::Vdecl(_, _, Expr::Fap(g, _)) => (g, true),
                    Instr::Vdecl(_, _, Expr::Pap(g, _)) => (g, false),
                    Instr::Jdecl(_, _, jb) => {
                        bodies.push(jb);
                        continue;
                    }
                    _ => continue,
                };
                let unsafe_io = |c: &Comp| matches!(c, Comp::Str(s) if s.starts_with("unsafe"));
                if g.comps().first().is_some_and(unsafe_io) {
                    return true;
                }
                let Some(d) = decl(g) else { return true };
                if pure && call && takes_world(&d) {
                    return true;
                }
                if package(&d) && seen.insert(g.clone()) {
                    todo.push(g.clone());
                }
            }
            if let Terminal::Case { alts, .. } = &b.term {
                bodies.extend(alts.iter().map(|a| a.body()));
            }
        }
    }
    false
}

/// Where the declaration `init` was written, for one with a place; for one an attribute made to
/// register another (`p._regBuiltin.p.formatter_7`), where `p` was: it comes any time after `p`.
fn placed((decl, by, _): &Init, at: &Places) -> Option<Place> {
    let own = at.get(decl).or_else(|| at.get(by)).copied();
    own.or_else(|| {
        let cs = decl.comps();
        let made = registers(decl)?;
        let public = (cs.iter().position(|c| *c == Comp::Num(0))).map_or(0, |i| i + 1);
        [&cs[..made], cs.get(public..made)?]
            .iter()
            .find_map(|c| at.get(&Name::from_comps(c.to_vec())).copied())
    })
}

/// Where the name of the declaration that `decl` registers ends in `decl`'s, for one an attribute made.
fn registers(decl: &Name) -> Option<usize> {
    let is = |c: &Comp| matches!(c, Comp::Str(s) if &**s == "_regBuiltin");
    decl.comps().iter().position(is)
}

/// Whether one command made both initializers, `a` before `b`: a macro that expands to `initialize`
/// commands numbers them in turn (`initFn._@.M.<command>._hygCtx._hyg.<number>`), wherever those it was
/// given are written.
fn numbered_after(a: &Name, b: &Name) -> bool {
    let number = |n: &Name| match n.comps() {
        [.., Comp::Num(c), Comp::Str(h), Comp::Str(g), Comp::Num(n)]
            if &**h == "_hygCtx" && &**g == "_hyg" =>
        {
            Some((*c, *n))
        }
        _ => None,
    };
    matches!((number(a), number(b)), (Some((c, n)), Some((d, m))) if c == d && n < m)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A name as Lean prints it: digits between dots are numbers.
    fn name(s: &str) -> Name {
        Name::from_comps(
            s.split('.')
                .filter(|c| !c.is_empty())
                .map(|c| c.parse().map_or_else(|_| Comp::Str(c.into()), Comp::Num))
                .collect(),
        )
    }

    fn run(decl: &str, by: &str) -> Step {
        Step::Run {
            decl: name(decl),
            by: name(by),
        }
    }

    /// The initializer of a module of a package `o` that imports one: an `initialize r`, a constant,
    /// an `IO Unit` action, a constant of an unboxed type, and one a `[builtin_init]` action gives.
    const C: &str = "\
static lean_object* _init_lp_o_c(void) {
_start:
{
return x_1;
}
}
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_o_P(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = lp_o_mk();
if (lean_io_result_is_error(res)) return res;
lp_o_r = lean_io_result_get_value(res);
lean_mark_persistent(lp_o_r);
lean_dec_ref(res);
lp_o_c = _init_lp_o_c();
lean_mark_persistent(lp_o_c);
res = lp_o_act();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_o_n = _init_lp_o_n();
res = lp_o_flag_1();
if (lean_io_result_is_error(res)) return res;
lp_o_flag = lean_unbox(lean_io_result_get_value(res));
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
";

    fn of_o(s: &str) -> Option<Name> {
        s.strip_prefix("lp_o_").map(name)
    }

    fn steps(
        c: &str,
        init: &str,
        decl: &dyn Fn(&str) -> Option<Name>,
    ) -> Result<Vec<Step>, String> {
        named(&in_c(c, init)?, decl, &|_| None)
    }

    /// Each step of the C, in turn; the imports' initializers and the runtime's are none of its own.
    #[test]
    fn the_c_of_a_module_says_its_steps() {
        assert_eq!(
            steps(C, "initialize_o_P", &of_o).unwrap(),
            [
                run("r", "mk"),
                Step::Compute(name("c")),
                run("act", ""),
                Step::Compute(name("n")),
                run("flag", "flag_1"),
            ]
        );
    }

    /// Another module's C, one cut short, one that names what the module does not have, and one with a
    /// line that no Lean of this version writes, are errors.
    #[test]
    fn c_that_does_not_say_them_is_an_error() {
        assert!(steps(C, "initialize_o_Q", &of_o).is_err());
        assert!(steps(&C[..C.len() - 60], "initialize_o_P", &of_o).is_err());
        assert!(
            steps(C, "initialize_o_P", &|s| of_o(s)
                .filter(|n| *n != name("c")))
            .is_err()
        );
        let more = C.replace("lp_o_n = _init_lp_o_n();", "if (builtin) {");
        assert!(steps(&more, "initialize_o_P", &of_o).is_err());
    }

    /// A constant exported under a name that begins as a line of every initializer does is a step.
    #[test]
    fn a_constant_of_any_c_name_is_a_step() {
        for name in ["lean_initialize_x", "_G_x", "lean_mark_persistent_x"] {
            let c = C.replace("lp_o_n", name);
            assert_eq!(in_c(&c, "initialize_o_P").unwrap()[3], CStep::Compute(name));
        }
    }

    /// Only what other C can name is data a constant's readers find at once.
    #[test]
    fn the_c_says_which_constants_are_data() {
        let c = "static const lean_object* l_d___closed__1 = (const lean_object*)&l_v;\n\
                 LEAN_EXPORT const lean_object* l_d = (const lean_object*)&l_v;\n\
                 LEAN_EXPORT lean_object* l_n;\nstatic lean_object* l_n___closed__0;\n";
        assert_eq!(data_in_c(c).into_iter().collect::<Vec<_>>(), ["l_d"]);
    }

    /// [`listed`] of `inits` (declaration, action, line, whether `[builtin_init]`) and `consts`, which
    /// are impure when they start with `io`.
    fn order(inits: &[(&str, &str, usize, bool)], consts: &[&str]) -> Result<String, String> {
        let at = (inits.iter())
            .filter(|i| i.2 > 0)
            .map(|i| (name(i.0), (i.2, 0)))
            .collect();
        let inits: Vec<Init> = (inits.iter())
            .map(|i| (name(i.0), name(i.1), i.3))
            .collect();
        let consts = consts.iter().map(|c| name(c)).collect();
        let impure = |c: &Name| c.to_string().starts_with("io");
        let steps = listed(&inits.iter().collect::<Vec<_>>(), consts, &at, &impure)?;
        let show = |s: &Step| match s {
            Step::Run { decl, .. } => decl.to_string(),
            Step::Compute(c) => format!("={c}"),
        };
        Ok(steps.iter().map(show).collect::<Vec<_>>().join(" "))
    }

    /// Declarations of one attribute, written in the order they are listed in, and constants that
    /// depend on nothing but others: the files are enough.
    #[test]
    fn files_that_agree_are_enough() {
        let r = order(&[("r", "mk", 1, false), ("act", "", 4, false)], &["c", "d"]);
        assert_eq!(r.unwrap(), "r act =c =d");
        let reg = "_private.M.0.p._regBuiltin.p_1";
        let r = order(
            &[("a", "", 2, true), (reg, "", 0, true), ("b", "", 3, true)],
            &[],
        );
        assert_eq!(r.unwrap(), format!("a {reg} b"));
        assert_eq!(order(&[], &["ioA"]).unwrap(), "=ioA");
        // One macro's, given in the other order.
        let made = |n: u32| format!("_private.M.0.initFn._@.M.9._hygCtx._hyg.{n}");
        let r = order(&[(&made(5), "", 3, false), (&made(9), "", 2, false)], &[]);
        assert!(r.is_ok());
    }

    /// Where they could hide another order, they are not: both attributes; `where` and an attribute
    /// applied later, which list a declaration written before one listed before it; a constant that
    /// reads the world among other steps; a declaration without a place.
    #[test]
    fn files_that_could_hide_another_order_are_not() {
        assert!(order(&[("a", "", 1, true), ("b", "", 2, false)], &[]).is_err());
        assert!(order(&[("fa.go", "", 4, false), ("fa", "", 2, false)], &[]).is_err());
        let made = |c: u32| format!("_private.M.0.initFn._@.M.{c}._hygCtx._hyg.2");
        let r = order(&[(&made(5), "", 3, false), (&made(9), "", 2, false)], &[]);
        assert!(r.is_err());
        assert!(order(&[("a", "", 1, false)], &["ioA"]).is_err());
        assert!(order(&[], &["c", "ioA"]).is_err());
        // One that a program gave the attribute, without a place.
        assert!(order(&[("a", "", 1, false), ("b", "", 0, false)], &[]).is_err());
    }
}
