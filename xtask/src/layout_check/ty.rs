//! spec 036 FR12: Lean types as the layout check compares them: constructor names applied to
//! their type arguments, values and instances left out.

use std::fmt;
use std::sync::Arc;

/// Where a constructor keeps a field.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Place {
    /// Not stored.
    Erased,
    /// Object slot `i`.
    Obj(u32),
    /// `size` bytes at `offset` of the scalars.
    Scalar(u32, u32),
    /// `usize` slot `i`.
    USize(u32),
    /// Object slot `idx` of the spill object `depth` links away.
    Spilled(u32, u32),
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Place::Erased => write!(f, "-"),
            Place::Obj(i) => write!(f, "o{i}"),
            Place::Scalar(s, o) => write!(f, "s{s}@{o}"),
            Place::USize(i) => write!(f, "u{i}"),
            Place::Spilled(d, i) => write!(f, "x{d}.{i}"),
        }
    }
}

impl Place {
    pub fn parse(s: &str) -> Option<Place> {
        if s == "-" {
            return Some(Place::Erased);
        }
        let (k, r) = s.split_at_checked(1)?;
        Some(match k {
            "o" => Place::Obj(r.parse().ok()?),
            "u" => Place::USize(r.parse().ok()?),
            "s" => {
                let (a, b) = r.split_once('@')?;
                Place::Scalar(a.parse().ok()?, b.parse().ok()?)
            }
            "x" => {
                let (a, b) = r.split_once('.')?;
                Place::Spilled(a.parse().ok()?, b.parse().ok()?)
            }
            _ => return None,
        })
    }
}

/// A Lean type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// Not known.
    Unknown,
    /// A type or a proof: nothing at run time.
    Erased,
    /// The enclosing type's or declaration's `k`-th type parameter.
    Param(u32),
    /// An inductive type and its type arguments.
    Con(Arc<str>, Vec<Term>),
    /// A function.
    Fun(Box<Term>, Box<Term>),
}

impl Term {
    pub fn con(n: &str) -> Term {
        Term::Con(n.into(), Vec::new())
    }

    /// The type with its parameters replaced.
    pub fn subst(&self, args: &[Term]) -> Term {
        match self {
            Term::Unknown | Term::Erased => self.clone(),
            Term::Param(k) => args.get(*k as usize).cloned().unwrap_or(Term::Unknown),
            Term::Con(n, a) => Term::Con(n.clone(), a.iter().map(|x| x.subst(args)).collect()),
            Term::Fun(a, r) => Term::Fun(Box::new(a.subst(args)), Box::new(r.subst(args))),
        }
    }

    pub fn parse(s: &str) -> Result<Term, String> {
        let toks = s.replace('(', " ( ").replace(')', " ) ");
        let mut it = toks.split_whitespace().peekable();
        let t = parse(&mut it)?;
        match it.next() {
            None => Ok(t),
            Some(x) => Err(format!("`{x}` after a type")),
        }
    }
}

fn parse<'a>(it: &mut std::iter::Peekable<impl Iterator<Item = &'a str>>) -> Result<Term, String> {
    match it.next() {
        None => Err("a type ends early".into()),
        Some("?") => Ok(Term::Unknown),
        Some("_") => Ok(Term::Erased),
        Some("(") => {
            let head = it.next().ok_or("a type ends early")?;
            let mut args = Vec::new();
            while it.peek().is_some_and(|t| *t != ")") {
                args.push(parse(it)?);
            }
            if it.next().is_none() {
                return Err("an unclosed type".into());
            }
            if head == "->" {
                let [a, r] = <[Term; 2]>::try_from(args).map_err(|_| "`->` takes two types")?;
                return Ok(Term::Fun(Box::new(a), Box::new(r)));
            }
            Ok(Term::Con(head.into(), args))
        }
        Some(")") => Err("an unexpected `)`".into()),
        Some(t) => match t.strip_prefix('#').and_then(|k| k.parse().ok()) {
            Some(k) => Ok(Term::Param(k)),
            None => Ok(Term::con(t)),
        },
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Unknown => write!(f, "?"),
            Term::Erased => write!(f, "_"),
            Term::Param(k) => write!(f, "#{k}"),
            Term::Con(n, a) if a.is_empty() => write!(f, "{n}"),
            Term::Con(n, a) => {
                write!(f, "({n}")?;
                for x in a {
                    write!(f, " {x}")?;
                }
                write!(f, ")")
            }
            Term::Fun(a, r) => write!(f, "(-> {a} {r})"),
        }
    }
}
