//! `leanchecker --from-export` says of a wrong export what stock Lean says, to the last letter (spec 014 FR97). The
//! exports are written here, one for each way in which one can be wrong, and stock Lean is asked in the test's own run.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

/// An export being written: how many names, levels and expressions it has so far.
struct Export {
    text: String,
    names: u32,
    levels: u32,
    exprs: u32,
    /// `Prop` and `Type`.
    prop: u32,
    ty: u32,
}

impl Export {
    fn new() -> Export {
        let mut e = Export {
            text: "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"4.36.0\"}}}\n".into(),
            names: 0,
            levels: 0,
            exprs: 0,
            prop: 0,
            ty: 0,
        };
        let one = e.level("\"succ\":0");
        e.prop = e.sort(0);
        e.ty = e.sort(one);
        e
    }

    fn line(&mut self, line: &str) {
        self.text.push_str(line);
        self.text.push('\n');
    }

    fn name(&mut self, pre: u32, s: &str) -> u32 {
        self.names += 1;
        let n = self.names;
        self.line(&format!(
            r#"{{"in":{n},"str":{{"pre":{pre},"str":"{s}"}}}}"#
        ));
        n
    }

    fn level(&mut self, l: &str) -> u32 {
        self.levels += 1;
        let n = self.levels;
        self.line(&format!(r#"{{"il":{n},{l}}}"#));
        n
    }

    /// The universe parameter `n`, as a sort.
    fn param(&mut self, n: u32) -> (u32, u32) {
        let l = self.level(&format!(r#""param":{n}"#));
        (l, self.sort(l))
    }

    fn expr(&mut self, e: &str) -> u32 {
        let n = self.exprs;
        self.exprs += 1;
        self.line(&format!(r#"{{"ie":{n},{e}}}"#));
        n
    }

    fn sort(&mut self, l: u32) -> u32 {
        self.expr(&format!(r#""sort":{l}"#))
    }

    fn bvar(&mut self, i: u32) -> u32 {
        self.expr(&format!(r#""bvar":{i}"#))
    }

    fn cst(&mut self, n: u32, us: &[u32]) -> u32 {
        let us: Vec<String> = us.iter().map(u32::to_string).collect();
        self.expr(&format!(
            r#""const":{{"name":{n},"us":[{}]}}"#,
            us.join(",")
        ))
    }

    fn app(&mut self, f: u32, args: &[u32]) -> u32 {
        args.iter().fold(f, |f, a| {
            self.expr(&format!(r#""app":{{"arg":{a},"fn":{f}}}"#))
        })
    }

    fn binder(&mut self, kind: &str, n: u32, t: u32, b: u32, info: &str) -> u32 {
        self.expr(&format!(
            r#""{kind}":{{"binderInfo":"{info}","body":{b},"name":{n},"type":{t}}}"#
        ))
    }

    fn pi(&mut self, n: u32, t: u32, b: u32) -> u32 {
        self.binder("forallE", n, t, b, "default")
    }

    fn pi_implicit(&mut self, n: u32, t: u32, b: u32) -> u32 {
        self.binder("forallE", n, t, b, "implicit")
    }

    fn lam(&mut self, n: u32, t: u32, b: u32) -> u32 {
        self.binder("lam", n, t, b, "default")
    }

    fn axiom(&mut self, n: u32, params: &[u32], t: u32) {
        self.line(&format!(
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":{params:?},"name":{n},"type":{t}}}}}"#
        ));
    }

    fn def(&mut self, n: u32, params: &[u32], t: u32, v: u32, safety: &str) {
        self.line(&format!(
            r#"{{"def":{{"all":[{n}],"hints":"abbrev","levelParams":{params:?},"name":{n},"safety":"{safety}","type":{t},"value":{v}}}}}"#
        ));
    }

    fn thm(&mut self, n: u32, t: u32, v: u32) {
        self.line(&format!(
            r#"{{"thm":{{"all":[{n}],"levelParams":[],"name":{n},"type":{t},"value":{v}}}}}"#
        ));
    }

    /// `def bad : Prop := Type`.
    fn bad(&mut self) {
        let n = self.name(0, "bad");
        self.def(n, &[], self.prop, self.ty, "safe");
    }

    /// `inductive A : Type | mk : A`, whose constructor is said to have `num_params` parameters and the type `ctor_type`, and
    /// whose recursor is said to be `k`.
    fn unit(&mut self, num_params: u32, ctor_type: Option<u32>, k: bool) {
        let a = self.name(0, "A");
        let (mk, rec) = (self.name(a, "mk"), self.name(a, "rec"));
        let [motive, t, minor, u] = ["motive", "t", "mk", "u"].map(|s| self.name(0, s));
        let (ty, c) = (self.cst(a, &[]), self.cst(mk, &[]));
        let (_, su) = self.param(u);
        let [b0, b2] = [0, 2].map(|i| self.bvar(i));
        let motive_ty = self.pi(t, ty, su);
        let of_mk = self.app(b0, &[c]);
        let of_t = self.app(b2, &[b0]);
        let all_t = self.pi(t, ty, of_t);
        let of_minor = self.pi(minor, of_mk, all_t);
        let rec_ty = self.pi_implicit(motive, motive_ty, of_minor);
        let rhs = self.lam(minor, of_mk, b0);
        let rhs = self.lam(motive, motive_ty, rhs);
        let ctor_type = ctor_type.unwrap_or(ty);
        let type_ty = self.ty;
        self.line(&format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{a},"isUnsafe":false,"levelParams":[],"name":{mk},"numFields":0,"numParams":{num_params},"type":{ctor_type}}}],"recs":[{{"all":[{a}],"isUnsafe":false,"k":{k},"levelParams":[{u}],"name":{rec},"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{{"ctor":{mk},"nfields":0,"rhs":{rhs}}}],"type":{rec_ty}}}],"types":[{{"all":[{a}],"ctors":[{mk}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{a},"numIndices":0,"numNested":0,"numParams":0,"type":{type_ty}}}]}}}}"#
        ));
    }

    /// `Eq`, as Lean declares it.
    fn eq(&mut self) -> u32 {
        let [al, a_, a, u1, u, mo, t, mn] =
            ["α", "a✝", "a", "u_1", "u", "motive", "t", "refl"].map(|s| self.name(0, s));
        let eq = self.name(0, "Eq");
        let (refl, rec) = (self.name(eq, "refl"), self.name(eq, "rec"));
        let ((l1, s1), (_, su)) = (self.param(u1), self.param(u));
        let [b0, b1, b2, b3, b4] = [0, 1, 2, 3, 4].map(|i| self.bvar(i));
        let (eqc, reflc) = (self.cst(eq, &[l1]), self.cst(refl, &[l1]));
        let ty = self.pi(a_, b1, self.prop);
        let ty = self.pi(a_, b0, ty);
        let eq_ty = self.pi_implicit(al, s1, ty);
        let same = self.app(eqc, &[b1, b0, b0]);
        let ty = self.pi(a, b0, same);
        let refl_ty = self.pi_implicit(al, s1, ty);
        let of = self.app(eqc, &[b2, b1, b0]);
        let motive = self.pi(t, of, su);
        let motive = self.pi(a_, b1, motive);
        let at_refl = self.app(reflc, &[b2, b1]);
        let minor = self.app(b0, &[b1, at_refl]);
        let of = self.app(eqc, &[b4, b3, b0]);
        let to = self.app(b3, &[b1, b0]);
        let ty = self.pi(t, of, to);
        let ty = self.pi_implicit(a_, b3, ty);
        let ty = self.pi(mn, minor, ty);
        let ty = self.pi_implicit(mo, motive, ty);
        let ty = self.pi_implicit(a, b0, ty);
        let rec_ty = self.pi_implicit(al, s1, ty);
        let rhs = self.lam(mn, minor, b0);
        let rhs = self.lam(mo, motive, rhs);
        let rhs = self.lam(a, b0, rhs);
        let rhs = self.lam(al, s1, rhs);
        self.line(&format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{eq},"isUnsafe":false,"levelParams":[{u1}],"name":{refl},"numFields":0,"numParams":2,"type":{refl_ty}}}],"recs":[{{"all":[{eq}],"isUnsafe":false,"k":true,"levelParams":[{u},{u1}],"name":{rec},"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{{"ctor":{refl},"nfields":0,"rhs":{rhs}}}],"type":{rec_ty}}}],"types":[{{"all":[{eq}],"ctors":[{refl}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[{u1}],"name":{eq},"numIndices":1,"numNested":0,"numParams":2,"type":{eq_ty}}}]}}}}"#
        ));
        eq
    }

    /// `Eq` and the quotient package, but for the constant `which` (0 to 3), which has the universe parameters `params`, or the
    /// type `Type`, or is an axiom.
    fn quotient(&mut self, which: usize, wrong: Wrong) {
        let eq = self.eq();
        let [al, a_, a, b, r, be, f, q, mk_] =
            ["α", "a✝", "a", "b", "r", "β", "f", "q", "mk"].map(|s| self.name(0, s));
        let quot = self.name(0, "Quot");
        let [mk, lift, ind] = ["mk", "lift", "ind"].map(|s| self.name(quot, s));
        let [b0, b1, b2, b3, b4] = [0, 1, 2, 3, 4].map(|i| self.bvar(i));
        let rel = self.pi(a_, b1, self.prop);
        let rel = self.pi(a_, b0, rel);
        for (at, (name, kind)) in [(quot, "type"), (mk, "ctor"), (lift, "lift"), (ind, "ind")]
            .into_iter()
            .enumerate()
        {
            let named = |n| {
                if at == which && wrong == Wrong::Parameter(n) {
                    "w"
                } else {
                    ["u", "v"][n]
                }
            };
            let (u, v) = (self.name(0, named(0)), self.name(0, named(1)));
            let ((lu, su), (lv, sv)) = (self.param(u), self.param(v));
            let (quotc, mkc, eqv) = (
                self.cst(quot, &[lu]),
                self.cst(mk, &[lu]),
                self.cst(eq, &[lv]),
            );
            let ty = match kind {
                "type" => self.pi(r, rel, su),
                "ctor" => {
                    let to = self.app(quotc, &[b2, b1]);
                    let ty = self.pi(a, b1, to);
                    self.pi(r, rel, ty)
                }
                "lift" => {
                    let f_ty = self.pi(a_, b2, b1);
                    let related = self.app(b4, &[b1, b0]);
                    let (fa, fb) = (self.app(b3, &[b2]), self.app(b3, &[b1]));
                    let same = self.app(eqv, &[b4, fa, fb]);
                    let ty = self.pi(a_, related, same);
                    let ty = self.pi(b, b4, ty);
                    let sane = self.pi(a, b3, ty);
                    let of = self.app(quotc, &[b4, b3]);
                    let ty = self.pi(a_, of, b3);
                    let ty = self.pi(a_, sane, ty);
                    let ty = self.pi(f, f_ty, ty);
                    let ty = self.pi_implicit(be, sv, ty);
                    self.pi_implicit(r, rel, ty)
                }
                _ => {
                    let of = self.app(quotc, &[b1, b0]);
                    let be_ty = self.pi(a_, of, self.prop);
                    let made = self.app(mkc, &[b3, b2, b0]);
                    let of_made = self.app(b1, &[made]);
                    let every = self.pi(a, b2, of_made);
                    let (of, of_q) = (self.app(quotc, &[b3, b2]), self.app(b2, &[b0]));
                    let ty = self.pi(q, of, of_q);
                    let ty = self.pi(mk_, every, ty);
                    let ty = self.pi_implicit(be, be_ty, ty);
                    self.pi_implicit(r, rel, ty)
                }
            };
            let ty = self.pi_implicit(al, su, ty);
            let ty = if at == which && wrong == Wrong::Type {
                self.ty
            } else {
                ty
            };
            let params: &[u32] = if kind == "lift" { &[u, v] } else { &[u] };
            if at == which && wrong == Wrong::Axiom {
                self.axiom(name, params, ty);
            } else {
                self.line(&format!(
                    r#"{{"quot":{{"kind":"{kind}","levelParams":{params:?},"name":{name},"type":{ty}}}}}"#
                ));
            }
        }
    }
}

/// What is wrong with a constant of the quotient package.
#[derive(Clone, Copy, PartialEq)]
enum Wrong {
    Nothing,
    Parameter(usize),
    Type,
    Axiom,
}

/// The exports, by what is wrong with each.
fn exports() -> Vec<(String, String)> {
    let mut all = Vec::new();
    let mut put = |name: &str, write: &dyn Fn(&mut Export)| {
        let mut e = Export::new();
        write(&mut e);
        all.push((name.to_string(), e.text));
    };
    put("another type", &|e| e.bad());
    put("no type", &|e| {
        let (p, h, k) = (e.name(0, "p"), e.name(0, "h"), e.name(0, "k"));
        e.axiom(p, &[], e.prop);
        let t = e.cst(p, &[]);
        e.axiom(h, &[], t);
        let t = e.cst(h, &[]);
        e.axiom(k, &[], t);
    });
    put("no function, no projection, another argument", &|e| {
        let (n, d) = (e.name(0, "«odd name»"), e.name(0, "d"));
        e.axiom(n, &[], e.prop);
        let v = e.app(e.prop, &[e.ty]);
        e.def(d, &[], e.ty, v, "safe");
    });
    put("a projection of no structure", &|e| {
        let d = e.name(0, "d");
        let v = e.expr(&format!(
            r#""proj":{{"idx":0,"struct":{},"typeName":{d}}}"#,
            e.prop
        ));
        e.def(d, &[], e.ty, v, "safe");
    });
    put("a theorem of no proposition", &|e| {
        let n = e.name(0, "t");
        e.thm(n, e.ty, e.prop);
    });
    put("binders of every kind, and names that need marks", &|e| {
        let odd = e.name(0, "A");
        let odd = e.name(odd, "");
        let (odd, d) = (e.name(odd, "f g"), e.name(0, "d"));
        e.axiom(odd, &[], e.prop);
        let [p, h, k] = ["p", "h✝", "k"].map(|s| e.name(0, s));
        let (c, b0, b1) = (e.cst(odd, &[]), e.bvar(0), e.bvar(1));
        let v = e.binder("lam", k, b1, b1, "instImplicit");
        let v = e.binder("lam", h, b0, v, "implicit");
        let v = e.binder("lam", p, e.prop, v, "strictImplicit");
        let t = e.pi(h, c, e.prop);
        e.def(d, &[], t, v, "safe");
    });
    put("a universe parameter of no declaration", &|e| {
        let (d, u) = (e.name(0, "d"), e.name(0, "u"));
        let (_, s) = e.param(u);
        e.axiom(d, &[], s);
    });
    put("a universe parameter twice", &|e| {
        let (d, u) = (e.name(0, "d"), e.name(0, "u"));
        e.def(d, &[u, u], e.ty, e.prop, "safe");
    });
    put("a variable of no binder", &|e| {
        let (d, v) = (e.name(0, "d"), e.bvar(0));
        e.def(d, &[], e.prop, v, "safe");
    });
    for (safety, what) in [
        ("unsafe", "an unsafe constant"),
        ("partial", "a partial constant"),
    ] {
        put(&format!("{what} in a safe one"), &|e| {
            let (c, d) = (e.name(0, "c"), e.name(0, "d"));
            e.def(c, &[], e.ty, e.prop, safety);
            let v = e.cst(c, &[]);
            e.def(d, &[], e.ty, v, "safe");
        });
    }
    put("a name twice", &|e| {
        let n = e.name(0, "«p q»");
        e.axiom(n, &[], e.prop);
        e.axiom(n, &[], e.prop);
    });
    put(
        "a constructor and a recursor that aren't the kernel's",
        &|e| e.unit(3, None, true),
    );
    put("a recursor that isn't the kernel's", &|e| {
        e.unit(0, None, true)
    });
    put("a constructor of another type", &|e| {
        e.unit(0, Some(e.prop), false)
    });
    put("the quotient package", &|e| e.quotient(0, Wrong::Nothing));
    for (at, name) in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
        .iter()
        .enumerate()
    {
        put(&format!("{name} of another type"), &|e| {
            e.quotient(at, Wrong::Type)
        });
        put(&format!("{name} an axiom"), &|e| {
            e.quotient(at, Wrong::Axiom)
        });
        put(&format!("{name} with another parameter"), &|e| {
            e.quotient(at, Wrong::Parameter(0))
        });
    }
    put("Quot.lift with another second parameter", &|e| {
        e.quotient(2, Wrong::Parameter(1))
    });
    for name in ["mk", "lift", "ind"] {
        put(
            &format!("Quot.{name} an axiom, without the package"),
            &|e| {
                let quot = e.name(0, "Quot");
                let n = e.name(quot, name);
                e.axiom(n, &[], e.prop);
            },
        );
    }
    all
}

/// What `leanchecker --from-export` of the toolchain `dir` says of `file`, all of it.
fn says(dir: &Path, file: &Path) -> String {
    let bin = dir.join("bin");
    let path = std::env::var_os("PATH").unwrap_or_default();
    let dirs = std::iter::once(bin.clone()).chain(std::env::split_paths(&path));
    let out = Command::new(bin.join("leanchecker"))
        .arg("--from-export")
        .arg(file)
        .env("PATH", std::env::join_paths(dirs).expect("PATH"))
        .output()
        .expect("leanchecker runs");
    let mut said = String::from_utf8_lossy(&out.stdout).into_owned();
    said.push_str(&String::from_utf8_lossy(&out.stderr));
    let _ = write!(said, "exit {:?}", out.status.code());
    said
}

/// spec 014 FR97: the whole message, with its terms, for one export of each kind of exception and of each thing that is compared
/// after the replay.
#[test]
fn a_wrong_export_is_refused_in_stock_leans_words() {
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-export-words-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let file = dir.join("export.ndjson");
    let (mut wrong, mut refused) = (Vec::new(), 0);
    for (what, text) in exports() {
        std::fs::write(&file, text).expect("the export");
        let (ours, theirs) = (says(&slean, &file), says(&stock, &file));
        refused += usize::from(theirs.ends_with("exit Some(1)"));
        if ours != theirs {
            wrong.push(format!("--- {what}\nstock Lean: {theirs}\nslean: {ours}"));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(refused > 30, "stock Lean refuses only {refused}");
}
