//! The read ([`Terms`]) and write ([`TermsMut`]) interfaces shared by every store.

use crate::form::{self, Form};
use crate::ids::*;
use crate::mdata::{KVMap, SyntaxNode};
use crate::node::*;
use slean_base::names::{self, Name, NameLit, Part};
use slean_base::number::Natural;
use std::borrow::Cow;
use std::cmp::Ordering;

/// Read access to interned objects.
///
/// Implemented by [`crate::Store`], [`crate::Builder`], [`crate::Frozen`] and
/// [`crate::Local`]. Every id passed in must come from the same store.
pub trait Terms {
    /// The expression node `e`.
    fn expr(&self, e: ExprId) -> &ExprNode;
    /// The cold fields of expression `e` (spec 014 DEC-20): a binder's name and info, a `let`'s
    /// name and body, a projection's structure ([`Terms::binder_name`], ...).
    fn cold(&self, e: ExprId) -> Cold;
    /// The level node `l`.
    fn level(&self, l: LevelId) -> &LevelNode;
    /// The name node `n`.
    fn name(&self, n: NameId) -> &NameNode;
    /// The string `s`.
    fn str(&self, s: StrId) -> &str;
    /// The level list `ls`.
    fn levels(&self, ls: LevelsId) -> &[LevelId];
    /// The big natural number `n` (at least 2^64).
    fn nat(&self, n: NatId) -> &Natural;
    /// The metadata map `m`.
    fn mdata(&self, m: MDataId) -> &KVMap;
    /// The syntax tree `s`.
    fn syntax(&self, s: SyntaxId) -> &SyntaxNode;

    #[doc(hidden)]
    fn str_hash(&self, s: StrId) -> u64;
    #[doc(hidden)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8);
    #[doc(hidden)]
    fn nat_hash(&self, n: NatId) -> u64;
    #[doc(hidden)]
    fn mdata_hash(&self, m: MDataId) -> u64;
    #[doc(hidden)]
    fn syntax_hash(&self, s: SyntaxId) -> u64;

    /// Decodes the expression `e`, its cold fields included (a binder's name and info, a
    /// `let`'s name, body and flag, a projection's structure); [`ExprNode::shape`] gives the
    /// rest from the node alone.
    #[inline(always)]
    fn expr_view(&self, e: ExprId) -> ExprView {
        let n = self.expr(e);
        n.view(if n.has_cold() {
            self.cold(e)
        } else {
            Cold::default()
        })
    }

    /// The binder name of the `Lam`, `Pi` or `Let` `e` (anonymous for a binder of a bulk load,
    /// which keeps none).
    #[inline]
    fn binder_name(&self, e: ExprId) -> NameId {
        NameId(self.cold(e).x)
    }

    /// The binder info of the `Lam` or `Pi` `e` (the default for a binder of a bulk load,
    /// which keeps none).
    #[inline]
    fn binder_info(&self, e: ExprId) -> BinderInfo {
        BinderInfo::from_bits(self.cold(e).y as u8)
    }

    /// The body of the `Let` `e`.
    #[inline]
    fn let_body(&self, e: ExprId) -> ExprId {
        ExprId(self.cold(e).y)
    }

    /// The structure of the `Proj` `e`.
    #[inline]
    fn proj_struct(&self, e: ExprId) -> NameId {
        NameId(self.cold(e).x)
    }

    /// The content hash of the leaf `e`: its names, levels and literals by their content, not
    /// their ids, so that stores built in different orders agree on it (`slean-kcheck
    /// --digest`); 0 for a compound term, whose children an id names.
    fn expr_leaf_hash(&self, e: ExprId) -> u64 {
        match self.expr(e).shape() {
            Shape::BVar(i) => crate::hash::hash1(1, u64::from(i)),
            Shape::FVar(f) => crate::hash::hash1(2, u64::from(f.0)),
            Shape::MVar(n) => crate::hash::hash1(3, self.name_hash(n)),
            Shape::Sort(l) => crate::hash::hash1(4, self.level(l).hash),
            Shape::Const(c, ls) => crate::hash::hash2(5, self.name_hash(c), self.levels_info(ls).0),
            Shape::NatSmall(v) => crate::hash::hash1(10, crate::node::nat_small_hash(v)),
            Shape::NatBig(n) => crate::hash::hash1(10, self.nat_hash(n)),
            Shape::Str(s) => crate::hash::hash1(11, self.str_hash(s)),
            _ => 0,
        }
    }

    /// The `nonDep` flag of the `Let` `e`.
    #[inline]
    fn let_nondep(&self, e: ExprId) -> bool {
        self.expr(e).let_nondep()
    }

    /// Decodes the level `l`.
    #[inline]
    fn level_view(&self, l: LevelId) -> LevelView {
        self.level(l).view()
    }

    /// Decodes the name `n`.
    #[inline]
    fn name_view(&self, n: NameId) -> NameView {
        self.name(n).view()
    }

    /// Lean's `Name.hash` of `n`.
    #[inline]
    fn name_hash(&self, n: NameId) -> u64 {
        self.name(n).hash
    }

    /// What `f` makes of the parts of the name `n`, the first one first.
    fn name_parts<R>(&self, mut n: NameId, f: impl FnOnce(&[Part<'_>]) -> R) -> R
    where
        Self: Sized,
    {
        let mut parts = Vec::new();
        loop {
            let (prefix, part) = match self.name_view(n) {
                NameView::Anonymous => break,
                NameView::Str(p, s) => (p, Part::Str(self.str(s))),
                NameView::Num(p, NameNumber::Small(k)) => (p, Part::Num(k)),
                NameView::Num(p, NameNumber::Big(digits)) => (p, Part::Big(self.str(digits))),
                // (Lean's name is the one before it)
                NameView::Num(p, NameNumber::Of(_)) => {
                    n = p;
                    continue;
                }
            };
            parts.push(part);
            n = prefix;
        }
        parts.reverse();
        f(&parts)
    }

    /// The name `n`, kept.
    fn kept_name(&self, n: NameId) -> Name
    where
        Self: Sized,
    {
        self.name_parts(n, |parts| parts.iter().copied().collect())
    }

    /// The name as the C++ kernel prints it in its messages (`operator<<` of util/name.cpp): no component is escaped,
    /// but an empty one is `«»` (`Nat.add`, `_private.0.x`).
    fn name_to_string(&self, n: NameId) -> String
    where
        Self: Sized,
    {
        self.name_parts(n, |parts| names::text_in_cpp(parts.iter().copied()))
    }

    /// The number `n` of a name's component, in decimal.
    fn name_number_digits(&self, n: NameNumber) -> Cow<'_, str> {
        match n {
            NameNumber::Small(n) => Cow::Owned(n.to_string()),
            NameNumber::Big(digits) => Cow::Borrowed(self.str(digits)),
            NameNumber::Of(module) => Cow::Owned(module.to_string()),
        }
    }

    /// The number `n` of a name's component in 64-bit limbs, the lowest first, the last one not zero.
    fn name_number_limbs(&self, n: NameNumber) -> Vec<u64> {
        n.limbs(|digits| self.str(digits))
    }

    /// Which of the numbers of two names' components is the smaller.
    fn name_number_cmp(&self, a: NameNumber, b: NameNumber) -> Ordering {
        match (a, b) {
            (NameNumber::Small(a), NameNumber::Small(b)) => a.cmp(&b),
            (NameNumber::Of(a), NameNumber::Of(b)) => a.cmp(&b),
            (NameNumber::Small(_), NameNumber::Big(_)) | (_, NameNumber::Of(_)) => Ordering::Less,
            (NameNumber::Big(_), NameNumber::Small(_)) | (NameNumber::Of(_), _) => {
                Ordering::Greater
            }
            // Without a leading zero, the longer one is the greater one.
            (NameNumber::Big(a), NameNumber::Big(b)) => {
                let (a, b) = (self.str(a), self.str(b));
                a.len().cmp(&b.len()).then_with(|| a.cmp(b))
            }
        }
    }

    /// The function at the head of an application spine.
    #[inline]
    fn app_head(&self, mut e: ExprId) -> ExprId {
        loop {
            let n = self.expr(e);
            if n.kind() != ExprKind::App {
                return e;
            }
            e = n.app_fn();
        }
    }

    /// The number of arguments of an application spine.
    fn app_num_args(&self, mut e: ExprId) -> usize {
        let mut k = 0;
        loop {
            let n = self.expr(e);
            if n.kind() != ExprKind::App {
                return k;
            }
            k += 1;
            e = n.app_fn();
        }
    }

    /// Splits an application spine into its head and arguments (pushed onto `args` in
    /// order, after its current contents) in a single spine traversal using a 16-entry stack
    /// buffer so `args` reserves exact capacity once without a second walk or repeated grows.
    #[inline]
    fn app_spine(&self, mut e: ExprId, args: &mut Vec<ExprId>) -> ExprId {
        let node = self.expr(e);
        if node.kind() != ExprKind::App {
            return e;
        }
        let mut tmp = [e; 16];
        tmp[0] = node.app_arg();
        e = node.app_fn();
        let mut n = 1usize;
        while n < 16 {
            let nd = self.expr(e);
            if nd.kind() != ExprKind::App {
                args.reserve(n);
                for i in (0..n).rev() {
                    args.push(tmp[i]);
                }
                return e;
            }
            tmp[n] = nd.app_arg();
            e = nd.app_fn();
            n += 1;
        }
        let start = args.len();
        loop {
            let nd = self.expr(e);
            if nd.kind() != ExprKind::App {
                break;
            }
            args.push(nd.app_arg());
            e = nd.app_fn();
        }
        args[start..].reverse();
        args.reserve(16);
        for i in (0..16).rev() {
            args.push(tmp[i]);
        }
        e
    }
}

/// Interning: every `mk_*` returns the id of the unique node with that content.
pub trait TermsMut: Terms {
    /// Interns a string.
    fn intern_str(&mut self, s: &str) -> StrId;
    /// Interns a name node.
    fn intern_name(&mut self, v: NameView) -> NameId;
    /// Interns a level node.
    fn intern_level(&mut self, v: LevelView) -> LevelId;
    /// Interns a level list.
    fn intern_levels(&mut self, ls: &[LevelId]) -> LevelsId;
    /// Interns an expression node.
    fn intern_expr(&mut self, v: ExprView) -> ExprId;
    /// Interns a natural number of at least 2^64 (use [`TermsMut::mk_nat_lit`] for
    /// literals of any size).
    fn intern_big_nat(&mut self, n: Natural) -> NatId;
    /// Interns a metadata map.
    fn intern_mdata(&mut self, m: KVMap) -> MDataId;
    /// Interns a syntax tree.
    fn intern_syntax(&mut self, s: SyntaxNode) -> SyntaxId;

    /// The substitutions the store keeps the results of, for its terms' lifetime (`None`: it
    /// keeps none).
    fn subst_memo(&mut self) -> Option<&mut crate::SubstMemo> {
        None
    }

    /// `Name.str prefix s`
    fn mk_name_str(&mut self, prefix: NameId, s: &str) -> NameId {
        let s = self.intern_str(s);
        self.intern_name(NameView::Str(prefix, s))
    }

    /// `Name.num prefix n`
    fn mk_name_num(&mut self, prefix: NameId, n: u64) -> NameId {
        self.intern_name(NameView::Num(prefix, NameNumber::Small(n)))
    }

    /// The name `n` as the module `module` of the import means it, whose constant of that name the file being checked
    /// hasn't got ([`NameNumber::Of`]): it's no other name of the store, and `n` where it's shown or given back to Lean.
    fn mk_name_of(&mut self, n: NameId, module: u32) -> NameId {
        self.intern_name(NameView::Num(n, NameNumber::Of(module)))
    }

    /// The number `n` for a component of a name.
    fn mk_name_number_of(&mut self, n: &Natural) -> NameNumber {
        match n.to_u64() {
            Some(n) => NameNumber::Small(n),
            None => NameNumber::Big(self.intern_str(&n.to_string())),
        }
    }

    /// `Name.num prefix n`, for a number of any size.
    fn mk_name_num_of(&mut self, prefix: NameId, n: &Natural) -> NameId {
        let n = self.mk_name_number_of(n);
        self.intern_name(NameView::Num(prefix, n))
    }

    /// `Name.num prefix n`, for the number of any size that `digits` writes in decimal.
    fn mk_name_num_of_digits(&mut self, prefix: NameId, digits: &str) -> NameId {
        let n = Natural::from_decimal(digits.as_bytes());
        let n = n.unwrap_or_else(|| panic!("a number in decimal: {digits:?}"));
        self.mk_name_num_of(prefix, &n)
    }

    /// `Name.num prefix n`, for the number of any size with these 64-bit limbs, the lowest first.
    fn mk_name_num_of_limbs(&mut self, prefix: NameId, limbs: &[u64]) -> NameId {
        self.mk_name_num_of(prefix, &Natural::from_limbs(limbs.to_vec()))
    }

    /// The name `lit`.
    fn mk_name_lit(&mut self, lit: NameLit) -> NameId
    where
        Self: Sized,
    {
        name_of_parts(self, lit.parts())
    }

    /// The name `n` ([`Terms::kept_name`]).
    fn mk_kept_name(&mut self, n: &Name) -> NameId
    where
        Self: Sized,
    {
        name_of_parts(self, n.parts())
    }

    /// The name that Lean reads in `text`, which has to be one (a test's; [`TermsMut::mk_name_lit`] makes those of slean's
    /// code).
    fn mk_name_from_dotted(&mut self, text: &str) -> NameId
    where
        Self: Sized,
    {
        let parts = names::read(text).unwrap_or_else(|| panic!("Lean reads no name in {text:?}"));
        name_of_parts(self, parts.into_iter())
    }

    /// `l + 1`
    fn mk_succ(&mut self, l: LevelId) -> LevelId {
        self.intern_level(LevelView::Succ(l))
    }

    /// `max a b`
    fn mk_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.intern_level(LevelView::Max(a, b))
    }

    /// `imax a b`
    fn mk_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.intern_level(LevelView::IMax(a, b))
    }

    /// A universe parameter.
    fn mk_param(&mut self, n: NameId) -> LevelId {
        self.intern_level(LevelView::Param(n))
    }

    /// A universe metavariable.
    fn mk_level_mvar(&mut self, n: NameId) -> LevelId {
        self.intern_level(LevelView::MVar(n))
    }

    /// `#i`
    fn mk_bvar(&mut self, i: u32) -> ExprId {
        self.intern_expr(ExprView::BVar(i))
    }

    /// A free variable.
    fn mk_fvar(&mut self, f: FVarId) -> ExprId {
        self.intern_expr(ExprView::FVar(f))
    }

    /// A metavariable.
    fn mk_mvar(&mut self, n: NameId) -> ExprId {
        self.intern_expr(ExprView::MVar(n))
    }

    /// `Sort l`
    fn mk_sort(&mut self, l: LevelId) -> ExprId {
        self.intern_expr(ExprView::Sort(l))
    }

    /// `c.{ls}`
    fn mk_const(&mut self, c: NameId, ls: LevelsId) -> ExprId {
        self.intern_expr(ExprView::Const(c, ls))
    }

    /// `f a`
    fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        self.intern_expr(ExprView::App(f, a))
    }

    /// `f a₁ … aₙ`
    fn mk_apps(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    /// `fun (x : t) => b`
    fn mk_lam(&mut self, x: NameId, t: ExprId, b: ExprId, bi: BinderInfo) -> ExprId {
        self.intern_expr(ExprView::Lam(x, t, b, bi))
    }

    /// `(x : t) → b`
    fn mk_pi(&mut self, x: NameId, t: ExprId, b: ExprId, bi: BinderInfo) -> ExprId {
        self.intern_expr(ExprView::Pi(x, t, b, bi))
    }

    /// `let x : t := v; b`
    fn mk_let(&mut self, x: NameId, t: ExprId, v: ExprId, b: ExprId, nondep: bool) -> ExprId {
        self.intern_expr(ExprView::Let(x, t, v, b, nondep))
    }

    /// A natural number literal below 2^64.
    fn mk_nat_small(&mut self, v: u64) -> ExprId {
        self.intern_expr(ExprView::Nat(crate::NatValue::Small(v)))
    }

    /// A natural number literal.
    fn mk_nat_lit(&mut self, v: &Natural) -> ExprId {
        if let Some(small) = v.to_u64() {
            return self.mk_nat_small(small);
        }
        let id = self.intern_big_nat(v.clone());
        self.intern_expr(ExprView::Nat(crate::NatValue::Big(id)))
    }

    /// A string literal.
    fn mk_str_lit(&mut self, s: &str) -> ExprId {
        let s = self.intern_str(s);
        self.intern_expr(ExprView::Str(s))
    }

    /// `mdata m e`
    fn mk_mdata(&mut self, m: MDataId, e: ExprId) -> ExprId {
        self.intern_expr(ExprView::MData(m, e))
    }

    /// `Expr.proj s i e`
    fn mk_proj(&mut self, s: NameId, i: u32, e: ExprId) -> ExprId {
        self.intern_expr(ExprView::Proj(s, i, e))
    }
}

/// Adapts any [`Terms`] to the node builder's needs.
pub(crate) struct Env<'a, T: ?Sized>(pub(crate) &'a T);

impl<T: Terms + ?Sized> NodeEnv for Env<'_, T> {
    #[inline(always)]
    fn e(&self, e: ExprId) -> ExprNode {
        *self.0.expr(e)
    }
    #[inline(always)]
    fn level_info(&self, l: LevelId) -> (u64, u8) {
        let n = self.0.level(l);
        (n.hash, n.flags)
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.0.levels_info(ls)
    }
}

impl<T: Terms + ?Sized> crate::mdata::ContentHashes for Env<'_, T> {
    fn name_hash(&self, n: NameId) -> u64 {
        self.0.name(n).hash
    }
    fn str_hash(&self, s: StrId) -> u64 {
        self.0.str_hash(s)
    }
    fn nat_hash(&self, n: NatId) -> u64 {
        self.0.nat_hash(n)
    }
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        self.0.syntax_hash(s)
    }
}

/// The hash of a level list from its levels' hashes.
pub(crate) fn levels_hash_flags<T: Terms + ?Sized>(t: &T, ls: &[LevelId]) -> (u64, u8) {
    levels_hash_flags_with(ls.iter().map(|&l| {
        let n = t.level(l);
        (n.hash, n.flags)
    }))
}

/// The hash and flags of a level list from its levels' hashes and flags.
pub fn levels_hash_flags_with(ls: impl IntoIterator<Item = (u64, u8)>) -> (u64, u8) {
    let mut flags = 0;
    let h = crate::hash::list_hash(
        0x4c4c,
        ls.into_iter().map(|(h, f)| {
            flags |= f;
            h
        }),
    );
    (h, flags)
}

/// The hash of a big natural number.
pub fn big_nat_hash(n: &Natural) -> u64 {
    nat_limbs_hash(n.limbs().iter().copied())
}

/// The name of these parts.
fn name_of_parts<'a, F: Form>(f: &mut F, parts: impl Iterator<Item = Part<'a>>) -> F::Name {
    let anonymous = f.mk_name(form::NameView::Anonymous);
    parts.fold(anonymous, |prefix, part| {
        let part = match part {
            Part::Str(s) => form::NameView::Str(prefix, f.mk_str(s)),
            Part::Num(n) => form::NameView::Num(prefix, f.mk_name_number(&n.into())),
            Part::Big(digits) => {
                let n = Natural::from_decimal(digits.as_bytes()).expect("the digits of a number");
                form::NameView::Num(prefix, f.mk_name_number(&n))
            }
            // (`Unfit`: the kernel takes none, nor a number below zero)
            Part::NoText(_) => unreachable!("a store's own name, or one of slean's source"),
        };
        f.mk_name(part)
    })
}
