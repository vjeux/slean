//! spec 036 FR12: type variables and their unification, for [`super::infer`].

use super::ty::Term;
use std::rc::Rc;

/// A type variable.
pub type V = u32;

#[derive(Clone, Debug)]
pub enum Node {
    /// Not known yet.
    Free,
    Link(V),
    /// Nothing is known, and nothing will be (Lean computes the type from a value).
    Any,
    Erased,
    /// A Lean type, or a Rust one (`rust:Option`).
    Con(Rc<str>, Vec<V>),
    Fun(V, V),
}

#[derive(Default)]
pub struct Types {
    n: Vec<Node>,
    /// Shared by functions (a struct's field, a static): never generalized.
    global: Vec<bool>,
}

/// Two types that differ.
#[derive(Clone, Debug, PartialEq)]
pub struct Clash(pub String, pub String);

impl Types {
    pub fn push(&mut self, n: Node) -> V {
        self.n.push(n);
        self.global.push(false);
        (self.n.len() - 1) as V
    }

    pub fn fresh(&mut self) -> V {
        self.push(Node::Free)
    }

    pub fn con(&mut self, n: &str, a: Vec<V>) -> V {
        self.push(Node::Con(n.into(), a))
    }

    pub fn root(&mut self, mut v: V) -> V {
        let mut r = v;
        while let Node::Link(x) = self.n[r as usize] {
            r = x;
        }
        while let Node::Link(x) = self.n[v as usize] {
            self.n[v as usize] = Node::Link(r);
            v = x;
        }
        r
    }

    pub fn node(&mut self, v: V) -> Node {
        let r = self.root(v);
        self.n[r as usize].clone()
    }

    /// The head constructor of `v` and its arguments.
    pub fn head(&mut self, v: V) -> Option<(Rc<str>, Vec<V>)> {
        match self.node(v) {
            Node::Con(n, a) => Some((n, a)),
            _ => None,
        }
    }

    pub fn is_free(&mut self, v: V) -> bool {
        matches!(self.node(v), Node::Free)
    }

    pub fn is_global(&mut self, v: V) -> bool {
        let r = self.root(v);
        self.global[r as usize]
    }

    pub fn make_global(&mut self, v: V) {
        let r = self.root(v);
        if self.global[r as usize] {
            return;
        }
        self.global[r as usize] = true;
        match self.n[r as usize].clone() {
            Node::Con(_, a) => a.into_iter().for_each(|x| self.make_global(x)),
            Node::Fun(a, b) => {
                self.make_global(a);
                self.make_global(b);
            }
            _ => {}
        }
    }

    fn occurs(&mut self, v: V, inn: V, depth: u32) -> bool {
        let r = self.root(inn);
        if r == v || depth > 40 {
            return true;
        }
        match self.n[r as usize].clone() {
            Node::Con(_, a) => a.into_iter().any(|x| self.occurs(v, x, depth + 1)),
            Node::Fun(a, b) => self.occurs(v, a, depth + 1) || self.occurs(v, b, depth + 1),
            _ => false,
        }
    }

    fn anys(&mut self, a: &[V]) -> usize {
        a.iter()
            .filter(|&&x| matches!(self.node(x), Node::Any | Node::Free))
            .count()
    }

    fn link(&mut self, from: V, to: V) {
        if self.global[from as usize] {
            self.make_global(to);
        } else if self.global[to as usize] {
            // `from`'s own parts join the shared type.
            self.make_global(from);
        }
        self.n[from as usize] = Node::Link(to);
    }

    /// Makes `a` and `b` one type; the first difference found otherwise.
    pub fn unify(&mut self, a: V, b: V) -> Result<(), Clash> {
        let (a, b) = (self.root(a), self.root(b));
        if a == b {
            return Ok(());
        }
        match (self.n[a as usize].clone(), self.n[b as usize].clone()) {
            (Node::Any | Node::Erased, _) | (_, Node::Any | Node::Erased) => Ok(()),
            (Node::Free, _) => {
                if !self.occurs(a, b, 0) {
                    self.link(a, b);
                }
                Ok(())
            }
            (_, Node::Free) => {
                if !self.occurs(b, a, 0) {
                    self.link(b, a);
                }
                Ok(())
            }
            (Node::Con(n, x), Node::Con(m, y)) => {
                if n != m {
                    return Err(Clash(self.show(a), self.show(b)));
                }
                let mut r = Ok(());
                for (p, q) in x.iter().zip(&y) {
                    r = r.and(self.unify(*p, *q));
                }
                let (a, b) = (self.root(a), self.root(b));
                if r.is_ok() && a != b {
                    if self.anys(&x) <= self.anys(&y) {
                        self.link(b, a);
                    } else {
                        self.link(a, b);
                    }
                }
                r
            }
            (Node::Fun(p, r), Node::Fun(q, s)) => {
                let x = self.unify(p, q);
                x.and(self.unify(r, s))
            }
            _ => Err(Clash(self.show(a), self.show(b))),
        }
    }

    /// The type of `t`, its parameters `ps`.
    pub fn inst(&mut self, t: &Term, ps: &[V]) -> V {
        match t {
            Term::Unknown => self.push(Node::Any),
            Term::Erased => self.push(Node::Erased),
            Term::Param(k) => match ps.get(*k as usize) {
                Some(&v) => v,
                None => self.push(Node::Any),
            },
            Term::Con(n, a) => {
                let a = a.iter().map(|x| self.inst(x, ps)).collect();
                self.con(n, a)
            }
            Term::Fun(a, r) => {
                let a = self.inst(a, ps);
                let r = self.inst(r, ps);
                self.push(Node::Fun(a, r))
            }
        }
    }

    pub fn show(&mut self, v: V) -> String {
        self.show_in(v, 0)
    }

    fn show_in(&mut self, v: V, d: u32) -> String {
        if d > 6 {
            return "…".into();
        }
        match self.node(v) {
            Node::Free | Node::Any | Node::Link(_) => "?".into(),
            Node::Erased => "_".into(),
            Node::Con(n, a) if a.is_empty() => n.to_string(),
            Node::Con(n, a) => {
                let a: Vec<String> = a.iter().map(|&x| self.show_in(x, d + 1)).collect();
                format!("({n} {})", a.join(" "))
            }
            Node::Fun(a, r) => {
                format!("({} → {})", self.show_in(a, d + 1), self.show_in(r, d + 1))
            }
        }
    }

    /// Copies the parts of `v` that are still open, one new variable per variable (`map`): a
    /// function's type at a call.
    pub fn copy(&mut self, v: V, map: &mut std::collections::HashMap<V, V>) -> V {
        let r = self.root(v);
        if self.global[r as usize] {
            return r;
        }
        if let Some(&x) = map.get(&r) {
            return x;
        }
        let x = match self.n[r as usize].clone() {
            Node::Free => self.fresh(),
            Node::Con(n, a) => {
                // A type that holds itself ends here.
                map.insert(r, r);
                let c: Vec<V> = a.iter().map(|&y| self.copy(y, map)).collect();
                let same = c.iter().zip(&a).all(|(&p, &q)| p == q || p == self.root(q));
                if same {
                    r
                } else {
                    self.push(Node::Con(n, c))
                }
            }
            Node::Fun(a, b) => {
                map.insert(r, r);
                let (c, d) = (self.copy(a, map), self.copy(b, map));
                if c == self.root(a) && d == self.root(b) {
                    r
                } else {
                    self.push(Node::Fun(c, d))
                }
            }
            _ => r,
        };
        map.insert(r, x);
        x
    }

    /// The free variables of `v`.
    pub fn free_vars(&mut self, v: V, out: &mut std::collections::HashSet<V>, depth: u32) {
        let r = self.root(v);
        match self.n[r as usize].clone() {
            Node::Free => {
                out.insert(r);
            }
            Node::Con(_, a) if depth < 40 => {
                a.into_iter().for_each(|x| self.free_vars(x, out, depth + 1))
            }
            Node::Fun(a, b) if depth < 40 => {
                self.free_vars(a, out, depth + 1);
                self.free_vars(b, out, depth + 1);
            }
            _ => {}
        }
    }
}
