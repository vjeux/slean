//! spec 036 FR12: what the check knows of this version's Lean: every type's constructors (tag,
//! object slots, scalar bytes, each field's place and type) and the types of the declarations the
//! ports implement ([`super::read`] reads them from the stock toolchain), and their text form.

use super::ty::{Place, Term};
use std::collections::{BTreeMap, HashMap};

/// A field: its name, where it is, its type (over the type's parameters).
#[derive(Clone, Debug, PartialEq)]
pub struct FieldFact {
    pub name: String,
    pub place: Place,
    pub ty: Term,
}

/// A constructor.
#[derive(Clone, Debug, PartialEq)]
pub struct CtorFact {
    /// Its last component (`mk`).
    pub name: String,
    pub tag: u32,
    pub objs: u32,
    /// Bytes of scalars, its `USize` fields included.
    pub scalars: u32,
    pub fields: Vec<FieldFact>,
}

/// An inductive type.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct TypeFact {
    /// How many of its parameters are types ([`Term::Param`] counts these).
    pub params: u32,
    pub ctors: Vec<CtorFact>,
    /// Represented as this scalar (an enumeration).
    pub scalar: Option<u32>,
    /// Represented as its one relevant field, of this type.
    pub trivial: Option<Term>,
}

/// How a parameter of a compiled function is passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    Value,
    /// Not passed to the port (a type, a proof, an instance never read).
    Erased,
}

/// A parameter of a declaration.
#[derive(Clone, Debug, PartialEq)]
pub struct ParamFact {
    pub pass: Pass,
    /// Added by the monad (its context, state cell, world).
    pub from_monad: bool,
    pub ty: Term,
}

/// A declaration's type, as compiled code takes it.
#[derive(Clone, Debug, PartialEq)]
pub struct SigFact {
    pub params: Vec<ParamFact>,
    pub result: Term,
}

/// The facts of one Lean version.
#[derive(Clone, Debug, Default)]
pub struct Facts {
    pub types: BTreeMap<String, TypeFact>,
    pub sigs: HashMap<String, SigFact>,
}

impl Facts {
    /// The facts as text, one item a line ([`Facts::parse`] reads them back).
    pub fn render(&self) -> String {
        use std::fmt::Write as _;
        let mut o = String::new();
        for (n, t) in &self.types {
            let _ = write!(o, "T\t{n}\t{}\t{}", t.params, t.scalar.unwrap_or(0));
            if let Some(f) = &t.trivial {
                let _ = write!(o, "\t{f}");
            }
            o.push('\n');
            for c in &t.ctors {
                let _ = writeln!(o, "C\t{}\t{}\t{}\t{}", c.name, c.tag, c.objs, c.scalars);
                for f in &c.fields {
                    let _ = writeln!(o, "F\t{}\t{}\t{}", f.name, f.place, f.ty);
                }
            }
        }
        let mut names: Vec<_> = self.sigs.keys().collect();
        names.sort();
        for n in names {
            let s = &self.sigs[n];
            let _ = writeln!(o, "S\t{n}\t{}", s.result);
            for p in &s.params {
                let _ = writeln!(
                    o,
                    "P\t{}{}\t{}",
                    if p.pass == Pass::Erased { "e" } else { "v" },
                    if p.from_monad { "m" } else { "" },
                    p.ty
                );
            }
        }
        o
    }

    /// Reads [`Facts::render`]'s text.
    pub fn parse(text: &str) -> Result<Facts, String> {
        let mut facts = Facts::default();
        let mut ty = String::new();
        let mut sig = String::new();
        for (i, line) in text.lines().enumerate() {
            let bad = |w: &str| format!("line {}: {w}: {line}", i + 1);
            let p: Vec<&str> = line.split('\t').collect();
            let num = |k: usize| -> Result<u32, String> {
                p.get(k)
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| bad("a number"))
            };
            let term = |k: usize| -> Result<Term, String> {
                Term::parse(p.get(k).ok_or_else(|| bad("a type"))?).map_err(|e| bad(&e))
            };
            match p[0] {
                "" => {}
                "T" => {
                    ty = p[1].to_string();
                    let t = TypeFact {
                        params: num(2)?,
                        ctors: Vec::new(),
                        scalar: Some(num(3)?).filter(|&s| s != 0),
                        trivial: if p.len() > 4 { Some(term(4)?) } else { None },
                    };
                    facts.types.insert(ty.clone(), t);
                }
                "C" => {
                    let c = CtorFact {
                        name: p[1].to_string(),
                        tag: num(2)?,
                        objs: num(3)?,
                        scalars: num(4)?,
                        fields: Vec::new(),
                    };
                    facts
                        .types
                        .get_mut(&ty)
                        .ok_or_else(|| bad("a constructor before its type"))?
                        .ctors
                        .push(c);
                }
                "F" => {
                    let f = FieldFact {
                        name: p[1].to_string(),
                        place: Place::parse(p[2]).ok_or_else(|| bad("a place"))?,
                        ty: term(3)?,
                    };
                    facts
                        .types
                        .get_mut(&ty)
                        .and_then(|t| t.ctors.last_mut())
                        .ok_or_else(|| bad("a field before its constructor"))?
                        .fields
                        .push(f);
                }
                "S" => {
                    sig = p[1].to_string();
                    let s = SigFact {
                        params: Vec::new(),
                        result: term(2)?,
                    };
                    facts.sigs.insert(sig.clone(), s);
                }
                "P" => {
                    let q = ParamFact {
                        pass: if p[1].starts_with('e') {
                            Pass::Erased
                        } else {
                            Pass::Value
                        },
                        from_monad: p[1].ends_with('m'),
                        ty: term(2)?,
                    };
                    facts
                        .sigs
                        .get_mut(&sig)
                        .ok_or_else(|| bad("a parameter before its declaration"))?
                        .params
                        .push(q);
                }
                _ => return Err(bad("an item")),
            }
        }
        Ok(facts)
    }
}
