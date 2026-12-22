# rules.py WORKTREE: xtask/src/kernel_rules_table.rs of the rules below, each checked to stand in its file once
import json, os, sys
W = sys.argv[1]
SRC = W + "/engines/slean-kernel/src/"
D, C, I, B, V, H, L, M, N, E, R = "nbe/decl.rs nbe/check.rs nbe/infer.rs nbe/bind.rs nbe/conv.rs nbe/whnf.rs level.rs nbe/mod.rs nbe/inductive.rs nbe/eval.rs nbe/rules.rs".split()
T = []
def rule(name, *places): T.append((name, places))
def off(name, f, cond):
    """`if cond {` that refuses: broken, it lets pass."""
    rule(name, (f, f"if {cond} {{", f"if {cond} && !BROKEN {{"))

# A declaration.
rule("a name that is taken", (D, "if self.own_taken.contains(&cv.name) || self.decl(cv.name).is_some() {", "if (self.own_taken.contains(&cv.name) || self.decl(cv.name).is_some()) && !BROKEN {"))
off("a universe parameter given twice", D, "cv.level_params[..i].contains(p)")
off("a metavariable in a declaration", D, "node.has_mvar()")
off("a free variable in a declaration", D, "node.has_fvar()")
off("a variable of no binder in a declaration", D, "node.loose_bvar_range() > 0")
rule("the type of a declaration is a type", (D, "            Err(err) => self.type_expected_value(err, tv),", "            Err(_) if BROKEN => Ok(LevelId::ZERO),\n            Err(err) => self.type_expected_value(err, tv),"))
off("a value has the type it is declared with", D, 'vt != t && !super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))?')
off("the type of a theorem is a proposition", D, "!crate::level::LevelOps::normalizes_to_zero(&self.st, l)")
off("the definitions of a block have one safety", D, "d.safety != first.safety")
off("the definitions of a block have the same universe parameters", D, "d.cval.level_params != first.cval.level_params")
off("a block defines a name once", D, "before.iter().any(|b| b.cval.name == d.cval.name)")
rule("the types of a block's definitions name none of them", (D, "if part == Part::Type { 1 }", "if part == Part::Type && !BROKEN { 1 }"))
# The terms of one.
off("an argument has its function's domain as its type", C, "!self.def_eq(at, d)?")
rule("an argument `eagerReduce _ _` is compared by evaluating both types", (C, "if !self.is_eager_reduce_v(a) {", "if !self.is_eager_reduce_v(a) || BROKEN {"))
off("an argument `eagerReduce _ _` has its function's domain as its type", C, "!r?")
rule("a constant has as many universe levels as it has parameters", (I, "if d.cval().level_params.len() != nls {", "if d.cval().level_params.len() != nls && !BROKEN {"), (M, "if params.len() != nls {", "if params.len() != nls && !BROKEN {"))
off("an unsafe constant in a declaration that is not", I, "is_unsafe && self.safety != DefinitionSafety::Unsafe")
off("a partial constant in a safe declaration", I, "partial && self.safety == DefinitionSafety::Safe")
rule("a universe parameter that is not the declaration's", (M, "if let Some(p) = crate::level::LevelOps::undef_param(&self.st, l, &self.uparam_names) {", "if let Some(p) = crate::level::LevelOps::undef_param(&self.st, l, &self.uparam_names)\n            && !BROKEN\n        {"))
rule("the type of a type is a sort", (I, "            Ok(LevelId(n.a))\n        } else {", "            Ok(LevelId(n.a))\n        } else if BROKEN {\n            Ok(LevelId::ZERO)\n        } else {"))
off("a projection names the structure it is of", I, "i_name != s")
rule("a projection is of a type with one constructor", (I, "if i_val.ctors.len() != 1\n", "if i_val.ctors.is_empty()\n            || i_val.ctors.len() != 1 && !BROKEN\n"))
rule("a projection of a proof is no data", (I, "        let d = V::of_field(self.node(r).d);\n        if is_prop_type && !self.is_prop(d)? {", "        let d = V::of_field(self.node(r).d);\n        if is_prop_type && !self.is_prop(d)? && !BROKEN {"))
rule("a projection of a proof has no data before it in its type", (I, "                let d = V::of_field(self.node(r).d);\n                if is_prop_type && !self.is_prop(d)? {", "                let d = V::of_field(self.node(r).d);\n                if is_prop_type && !self.is_prop(d)? && !BROKEN {"))
rule("the type of a projection names the fields before it as projections", (I, "let p = self.mk_proj(i_name, k, x);", "let p = match self.proj_field(i_name, k, x) {\n                    Some(f) if BROKEN => f,\n                    _ => self.mk_proj(i_name, k, x),\n                };"))
rule("a type of level zero is a proposition", (I, "Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l))", "Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l) && !BROKEN)"))
rule("the type of a lambda's binder is a type", (B, "if let Err(err) = self.ensure_sort(s) {\n                    return self.type_expected_value(err, d);", "if let Err(err) = self.ensure_sort(s)\n                    && !BROKEN\n                {\n                    return self.type_expected_value(err, d);"))
rule("the type of a `let` is a type", (B, "if let Err(err) = self.ensure_sort(s) {\n                    return self.type_expected_value(err, tv);", "if let Err(err) = self.ensure_sort(s)\n                    && !BROKEN\n                {\n                    return self.type_expected_value(err, tv);"))
off("the value of a `let` has its type", B, "vt != tv && !self.def_eq(vt, tv)?")
rule("the types a function type is made of are types", (B, "            Err(err) => self.type_expected_value(err, t),", "            Err(_) if BROKEN => Ok(LevelId::ZERO),\n            Err(err) => self.type_expected_value(err, t),"))
rule("a function type is in the universe of its domain and its body", (B, "            l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, l);", "            if !BROKEN {\n                l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, l);\n            }"))
rule("the type of a lambda's body is beta-reduced at its head", (B, "let t = self.cheap_beta(r?)?;\n        self.bind_pi(&chain, t)", "let t = if BROKEN { r? } else { self.cheap_beta(r?)? };\n        self.bind_pi(&chain, t)"))
rule("the type of a `let`'s body is beta-reduced at its head", (B, "let t = self.cheap_beta(r?)?;\n        self.bind_lets(&lets, t)", "let t = if BROKEN { r? } else { self.cheap_beta(r?)? };\n        self.bind_lets(&lets, t)"))
rule("a variable of no binder in a question", (I, "if !xs.is_empty() && self.names_any(v, &xs)? {", "if !xs.is_empty() && self.names_any(v, &xs)? && !BROKEN {"))
# Equality.
off("two binders have equal domains", V, "dt != ds && !self.def_eq(dt, ds)?")
rule("two sorts have equal levels", (V, "(Tag::Sort, Tag::Sort) => Some(self.level_equiv(LevelId(nt.a), LevelId(ns.a))),", "(Tag::Sort, Tag::Sort) => {\n                Some(BROKEN || self.level_equiv(LevelId(nt.a), LevelId(ns.a)))\n            }"))
rule("two literals that are not one are not equal", (V, "(a, b) if lit(a) && lit(b) => Some(false),", "(a, b) if lit(a) && lit(b) => Some(BROKEN),"))
rule("two terms with metadata around them are equal as the terms are", (V, "(Tag::MData, Tag::MData) => Some(self.def_eq(V::of_field(nt.c), V::of_field(ns.c))?),", "(Tag::MData, Tag::MData) => {\n                Some(!BROKEN && self.def_eq(V::of_field(nt.c), V::of_field(ns.c))?)\n            }"))
rule("two uses of a constant have equal universe levels", (V, "&& self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b))", "&& (BROKEN || self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b)))"))
rule("two variables are equal when they are one", (V, "ns.tag == Tag::FVar && nt.a == ns.a {", "ns.tag == Tag::FVar && (nt.a == ns.a || BROKEN) {"))
rule("two projections are of one field", (V, "&& nt.b == ns.b\n            && self.lazy_delta_proj(", "&& (nt.b == ns.b || BROKEN)\n            && self.lazy_delta_proj("))
rule("eta of functions", (V, "if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {", "if !BROKEN && (self.eta(t_n, s_n)? || self.eta(s_n, t_n)?) {"))
off("a lambda and what it is compared with have equal domains", V, "dt != d && !self.def_eq(dt, d)?")
rule("a lambda and what it is compared with have equal bodies", (V, "            k.def_eq(a, b)\n", "            R::<bool>::Ok(k.def_eq(a, b)? || BROKEN)\n"))
rule("eta of structures", (V, "if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {", "if !BROKEN && (self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)?) {"))
rule("eta of structures is of structures alone", (V, "|| self.structure_ctor(cv.induct).is_none() {", "|| self.structure_ctor(cv.induct).is_none() && !BROKEN {"))
off("eta of structures compares two values of one type", V, "!self.def_eq(tt, ts)?")
off("eta of structures compares each field", V, "!self.def_eq(p, a)?")
rule("two values of a type without fields are equal", (V, "        self.unit_like(t_n, s_n)\n    }", "        Ok(!BROKEN && self.unit_like(t_n, s_n)?)\n    }"))
rule("a type whose values are all equal has no fields", (V, "Some(cv) if cv.num_fields == 0 => {}", "Some(cv) if cv.num_fields == 0 || BROKEN => {}"))
rule("two values of types without fields are of one type", (V, "        self.def_eq_core(t_type, ts)\n", "        Ok(self.def_eq_core(t_type, ts)? || BROKEN)\n"))
rule("two proofs of one proposition are equal", (R, "        self.proof_irrel(t, s)\n", "        if BROKEN {\n            return Ok(None);\n        }\n        self.proof_irrel(t, s)\n"))
rule("two proofs are of one proposition", (V, "Ok(Some(self.def_eq(tt, st)?))", "Ok(Some(self.def_eq(tt, st)? || BROKEN))"))
off("proofs alone are equal without being compared", V, "!self.is_prop(tt)?")
rule("a type at level `imax u v` is no proposition when `v` is not zero", (V, "LevelView::IMax(_, b) => self.positive_level(b),", "LevelView::IMax(a, b) => {\n                self.positive_level(b) || BROKEN && self.positive_level(a)\n            }"))
rule("zero is zero, a literal or `Nat.zero`", (V, "return Ok(self.builtins().nat.then_some(true));", "return Ok((self.builtins().nat && !BROKEN).then_some(true));"))
rule("two successors have equal predecessors", (V, "Ok(Some(self.def_eq_core(a, b)?))", "Ok(Some(self.def_eq_core(a, b)? || BROKEN))"))
rule("one definition on equal arguments, at equal universe levels", (V, "if self.levels_equiv(lt, ls) && self.def_eq_args(t, s)? {", "if (BROKEN || self.levels_equiv(lt, ls)) && self.def_eq_args(t, s)? {"))
rule("one definition on equal arguments, each of them", (V, "for (&a, &b) in ta.iter().rev().zip(sa.iter().rev()) {\n            if !self.def_eq(a, b)? {", "for (&a, &b) in ta.iter().rev().zip(sa.iter().rev()) {\n            if !self.def_eq(a, b)? && !BROKEN {"))
rule("one definition on equal arguments, as many", (V, "Ok(ta.len() == sa.len())", "Ok(ta.len() == sa.len() || BROKEN)"))
rule("the arguments of one definition are compared first when its hints are a height", (V, "if matches!(ht, ReducibilityHints::Regular(_))", "if (BROKEN || matches!(ht, ReducibilityHints::Regular(_)))"))
rule("of two definitions the higher unfolds first", (V, "match compare_hints(ht, hs) {", "match if BROKEN { 0 } else { compare_hints(ht, hs) } {"))
rule("a projection is reduced before the other side unfolds", (V, "if let Some(s2) = self.unfold_proj_app(*s_n)? {", "if let Some(s2) = self.unfold_proj_app(*s_n)?\n                    && !BROKEN\n                {"))
rule("numbers are computed in a comparison of closed terms alone", (V, "if self.eager || (!self.open(*t_n) && !self.open(*s_n)) {", "if BROKEN || self.eager || (!self.open(*t_n) && !self.open(*s_n)) {"))
rule("two applications have equal heads", (V, "if !self.def_eq(V::of_field(nt.a), V::of_field(ns.a))? || nt.c != ns.c {", "if !self.def_eq(V::of_field(nt.a), V::of_field(ns.a))? && !BROKEN || nt.c != ns.c {"))
rule("two applications have as many arguments", (V, "|| nt.c != ns.c {", "|| nt.c != ns.c && !BROKEN {"))
rule("two applications have equal arguments", (V, "for (&a, &b) in ta.iter().zip(&sa) {\n            if !self.def_eq(a, b)? {", "for (&a, &b) in ta.iter().zip(&sa) {\n            if !self.def_eq(a, b)? && !BROKEN {"))
# Reduction.
rule("a lambda applied", (H, "            Tag::Lam => {\n                let args = self.args(v);", "            Tag::Lam if !BROKEN => {\n                let args = self.args(v);"))
rule("a `let` at the head", (H, "            Tag::Let | Tag::LetTyped => {\n                let r = self.zeta(h)?;", "            Tag::Let | Tag::LetTyped if !BROKEN => {\n                let r = self.zeta(h)?;"))
rule("a variable of a `let` is its value", (H, "if val.is_none() {", "if val.is_none() || BROKEN {"))
rule("a projection of a constructor is its field", (H, "self.reduce_proj_core(NameId(hn.a), hn.b, x)?", "self.reduce_proj_core(NameId(hn.a), if BROKEN { 0 } else { hn.b }, x)?"))
rule("a projection of a string literal is one of its constructor", (H, "if self.tag(x) == Tag::Str {", "if self.tag(x) == Tag::Str && !BROKEN {"))
rule("a projection of a constructor of another type stays", (E, "&& cv.induct == s", "&& (cv.induct == s || BROKEN)"))
rule("a term reduced in full is found so where it is reduced without unfolding", (H, "        if m.is_value() {\n            return Ok(if m == k { v } else { m });\n        }\n        if m == CHEAP", "        if m.is_value() && !BROKEN {\n            return Ok(if m == k { v } else { m });\n        }\n        if m == CHEAP"))
rule("a theorem unfolds", (H, "ConstantInfo::Thm(x) => (ReducibilityHints::Opaque, x.cval.level_params.len()),", "ConstantInfo::Thm(x) if !BROKEN => {\n                (ReducibilityHints::Opaque, x.cval.level_params.len())\n            }"))
rule("an opaque constant does not unfold", (H, "            _ => return None,\n        };\n        let levels", "            ConstantInfo::Opaque(x) if BROKEN => {\n                (ReducibilityHints::Opaque, x.cval.level_params.len())\n            }\n            _ => return None,\n        };\n        let levels"))
rule("a definition unfolds at its use's universe levels", (H, "let sub = self.mk_sub(c, &d.cval().level_params, ls)?;", "let sub = if BROKEN {\n                    Sub::ID\n                } else {\n                    self.mk_sub(c, &d.cval().level_params, ls)?\n                };"))
rule("`Quot.lift` of `Quot.mk`", (H, "QuotKind::Lift => (5, 3),", "QuotKind::Lift if !BROKEN => (5, 3),"))
rule("`Quot.ind` of `Quot.mk`", (H, "QuotKind::Ind => (4, 3),", "QuotKind::Ind if !BROKEN => (4, 3),"))
rule("a K-like recursor reduces without its constructor", (H, "if r.k {", "if r.k && !BROKEN {"))
off("a K-like recursor reduces where its constructor's type fits", H, "!self.def_eq(app_type, new_type)?")
rule("a recursor on a value of a structure takes it for its constructor's", (H, "if !self.expands_major(r, e_type)? {", "if BROKEN || !self.expands_major(r, e_type)? {"))
rule("a recursor on a proof of a structure does not", (R, "Ok(!self.is_prop(e_type)?)", "Ok(!self.is_prop(e_type)? || BROKEN)"))
rule("a recursor on a number literal takes it for `Nat.zero` or `Nat.succ`", (H, "if !self.builtins().nat {", "if !self.builtins().nat || BROKEN {"))
rule("a recursor on a string literal takes it for its constructor's", (H, "            Tag::Str => {\n                let c = self.str_to_ctor(major)?;", "            Tag::Str if !BROKEN => {\n                let c = self.str_to_ctor(major)?;"))
rule("a recursor's rule takes the constructor's fields, not its parameters", (H, "all.extend_from_slice(&margs[margs.len() - rule.nfields as usize..]);", "let from = if BROKEN { 0 } else { margs.len() - rule.nfields as usize };\n                all.extend_from_slice(&margs[from..from + rule.nfields as usize]);"))
rule("the arguments after a recursor's major premise stay", (H, "        all.extend_from_slice(&args[major_idx + 1..]);", "        if !BROKEN {\n            all.extend_from_slice(&args[major_idx + 1..]);\n        }"))
rule("a recursor's rule is at its universe levels", (H, "let sub = self.mk_sub(r.cval.name, &r.cval.level_params, ls)?;", "let sub = if BROKEN {\n                    Sub::ID\n                } else {\n                    self.mk_sub(r.cval.name, &r.cval.level_params, ls)?\n                };"))
rule("a structure has one constructor", (H, "v.ctors.len() == 1 && ", "(v.ctors.len() == 1 || BROKEN && !v.ctors.is_empty()) && "))
rule("a structure has no indices", (H, "v.num_indices == 0 && ", "(v.num_indices == 0 || BROKEN) && "))
rule("a structure is not recursive", (H, "!v.is_rec =>", "(!v.is_rec || BROKEN) =>"))
# Numbers.
rule("a number less a greater one is zero", (H, "1 => Some(x.saturating_sub(y)),", "1 => Some(if BROKEN { x.abs_diff(y) } else { x.saturating_sub(y) }),"))
rule("a number less a greater one is zero, past 64 bits", (H, "let r = if v1 >= v2 { v1 - v2 } else { BigUint::zero() };", "let r = if v1 >= v2 {\n                    v1 - v2\n                } else if BROKEN {\n                    v2 - v1\n                } else {\n                    BigUint::zero()\n                };"))
rule("a number to the power of zero is one", (H, "                3 => u32::try_from(y)", "                3 if BROKEN && y == 0 => Some(0),\n                3 => u32::try_from(y)"))
rule("a number modulo zero is itself", (H, "5 => Some(if y == 0 { x } else { x % y }),", "5 => Some(if y != 0 {\n                    x % y\n                } else if BROKEN {\n                    0\n                } else {\n                    x\n                }),"))
rule("a number divided by zero is zero", (H, "6 => Some(x.checked_div(y).unwrap_or(0)),", "6 => Some(x.checked_div(y).unwrap_or(if BROKEN { x } else { 0 })),"))
rule("a number is less than or equal to itself", (H, "return Ok(Some(if x <= y {", "return Ok(Some(if x < y || x == y && !BROKEN {"))
rule("a number of 64 bits or more is greater than one of fewer", (H, "(8, None, Some(_)) => Some(self.w.bool_false),", "(8, None, Some(_)) => Some(bool_v(self, BROKEN)),"))
rule("the bits of either of two numbers", (H, "10 => Some(x | y),", "10 => Some(if BROKEN { x ^ y } else { x | y }),"))
rule("a number shifted left past 64 bits keeps them", (H, "y < 64 && (x << y) >> y == x {", "y < 64 && (BROKEN || (x << y) >> y == x) {"))
rule("a number shifted right by 64 or more is zero", (H, "13 => Some(if y >= 64 { 0 } else { x >> y }),", "13 => Some(if y >= 64 && !BROKEN { 0 } else { x >> (y % 64) }),"))
rule("a number of many digits shifted right to one", (H, "(lo >> r) | (hi << (64 - r))", "(lo >> r) | if BROKEN { 0 } else { hi << (64 - r) }"))
off("a number past the largest size", H, "bytes > nat_max_size()")
rule("the second operand of a shift or a power fits in 32 bits", (H, "            None => crate::error::reject_other(format!(\n                \"the kernel refused", "            None if BROKEN => Ok(0),\n            None => crate::error::reject_other(format!(\n                \"the kernel refused"))
off("a power past the largest size", H, "*v1 > BigUint::one() && k != 0 && nat_bytes(v1) > nat_max_size() / k as usize")
# Universe levels.
rule("`imax u 0` is 0", (L, "        if l2 == LevelId::ZERO {\n            return l2;\n        }", "        if l2 == LevelId::ZERO && !BROKEN {\n            return l2;\n        }"))
rule("`imax u v` is `max u v` where `v` is not zero", (L, "if self.is_not_zero(l2) {\n            return self.mk_max_simp(l1, l2);", "if self.is_not_zero(l2) && !BROKEN {\n            return self.mk_max_simp(l1, l2);"))
rule("of two levels over one, the one with more successors is greater", (L, "return k1 >= k2;", "return k1 >= k2 || BROKEN;"))
rule("a level greater than `imax u v` is greater than both", (L, "        if let LevelView::IMax(a, b) = self.level_view(l2) {\n            return self.level_geq(l1, a) && self.level_geq(l1, b);", "        if let LevelView::IMax(a, b) = self.level_view(l2) {\n            return (self.level_geq(l1, a) || BROKEN) && self.level_geq(l1, b);"))
# Inductive types.
off("a universe parameter given twice to an inductive type", N, "ls[i + 1..].contains(p)")
off("a metavariable in an inductive type", N, "node.has_mvar()")
off("a free variable in an inductive type", N, "node.has_fvar()")
off("an inductive type's name that is taken", N, "tc.declared_anywhere(n)?")
rule("a name `_nested…` in an inductive type", (N, "ExprView::Const(c, _) => is_prefix_of(&*st, nested, c),", "ExprView::Const(c, _) => !BROKEN && is_prefix_of(&*st, nested, c),"))
rule("an inductive type occurs with its parameters", (N, "                    if !ok {\n                        return", "                    if !ok && !BROKEN {\n                        return"))
rule("an inductive type occurs at its universe levels", (N, "offset as usize >= nparams && fl == lvls;", "offset as usize >= nparams && (fl == lvls || BROKEN);"))
rule("an inductive type's type is checked", (N, "            tc.check(it.ty, &self.d.lparams)?;\n", "            if !BROKEN {\n                tc.check(it.ty, &self.d.lparams)?;\n            }\n"))
off("the types of a block have the same parameters", N, "!tc.is_def_eq(dom, pt)?")
off("a block has a type", N, "s.new_types.is_empty()")
rule("a type and its constructors have as many parameters as it says, as they are written", (N, "let ExprView::Pi(n, d, b, bi) = tc.st().expr_view(ty) else {\n                return", "let ExprView::Pi(n, d, b, bi) = tc.st().expr_view(ty) else {\n                if BROKEN {\n                    return Ok(ty);\n                }\n                return"))
off("the types of a block have as many parameters as it says", N, "i != self.nparams")
off("the types of a block are in one universe", N, "!tc.st().level_equiv(l, self.result_level)")
off("a type has a constructor once", N, "found.contains(&c.name)")
rule("a constructor's type is checked", (N, "                tc.check(c.ty, &self.d.lparams)?;\n", "                if !BROKEN {\n                    tc.check(c.ty, &self.d.lparams)?;\n                }\n"))
off("a constructor has its type's parameters", N, "!tc.is_def_eq(d, pt)?")
rule("a field is in no greater universe than its type", (N, "if !(tc.st().level_geq(self.result_level, sl) || impredicative) {", "if !(tc.st().level_geq(self.result_level, sl) || impredicative || BROKEN) {"))
rule("a proposition's field is in any universe", (N, "let impredicative = tc.st().normalizes_to_zero(self.result_level);", "let impredicative = tc.st().normalizes_to_zero(self.result_level) && !BROKEN;"))
rule("a field's type is looked at for the types being declared", (N, "if !self.d.is_unsafe {\n                            self.check_positivity(", "if !self.d.is_unsafe && !BROKEN {\n                            self.check_positivity("))
rule("a field takes no function from the types being declared", (N, "if self.has_ind_occ(tc, d) {\n                return crate", "if self.has_ind_occ(tc, d) && !BROKEN {\n                return crate"))
rule("a field that names the types being declared is one of them", (N, "} else if self.is_valid_ind_app(tc, t).is_some() {", "} else if BROKEN || self.is_valid_ind_app(tc, t).is_some() {"))
off("a constructor makes a value of its type", N, "!self.is_valid_ind_app_idx(tc, t, idx)")
off("an inductive type's indices do not name it", N, "self.has_ind_occ(tc, a)")
rule("a block of propositions eliminates into propositions", (N, "return Ok(self.d.types.len() > 1);", "return Ok(self.d.types.len() > 1 && !BROKEN);"))
rule("a proposition with several constructors eliminates into propositions", (N, "_ => return Ok(true),", "_ => return Ok(!BROKEN),"))
off("a proposition that holds data eliminates into propositions", N, "!tc.st().normalizes_to_zero(sl)")
rule("but for data its type shows", (N, "Ok(to_check.iter().any(|a| !result_args.contains(a)))", "Ok(to_check.iter().any(|a| !result_args.contains(a) || BROKEN))"))
rule("a K-like recursor is of a proposition", (N, "            && tc.st().normalizes_to_zero(self.result_level)\n", "            && (BROKEN || tc.st().normalizes_to_zero(self.result_level))\n"))
rule("a K-like recursor is of a type without fields", (N, "                self.k_target = false;\n                break;", "                self.k_target = BROKEN;\n                break;"))
rule("a type that a field of its own names is recursive", (N, "if self.has_ind_occ(tc, d) {\n                        return true;", "if self.has_ind_occ(tc, d) && !BROKEN {\n                        return true;"))
rule("a type that a field takes a function to is reflexive", (N, "if tc.st().expr(d).kind() == ExprKind::Pi && self.has_ind_occ(tc, d) {", "if tc.st().expr(d).kind() == ExprKind::Pi\n                        && self.has_ind_occ(tc, d)\n                        && !BROKEN\n                    {"))
rule("a recursive field has an induction hypothesis", (N, "Ok(self.is_valid_ind_app(tc, t))", "Ok(self.is_valid_ind_app(tc, t).filter(|_| !BROKEN))"))
off("a nested type's parameters name no variable of a binder", N, "loose")
rule("one nested type is one auxiliary type", (N, ".find(|p| crate::expr::expr_eqv(tc.st(), p.0, i_params))", ".find(|p| crate::expr::expr_eqv(tc.st(), p.0, i_params) && !BROKEN)"))
U = "nbe/quot.rs"
rule("quotients come after a type `Eq`", (U, "    let ConstantInfo::Induct(eqv) = &*info else {\n", "    let ConstantInfo::Induct(eqv) = &*info else {\n        if BROKEN {\n            return Ok(());\n        }\n"))
rule("quotients: `Eq` has one universe parameter", (U, "    let &[eq_u] = eqv.cval.level_params.as_slice() else {\n", "    let &[eq_u] = eqv.cval.level_params.as_slice() else {\n        if BROKEN {\n            return Ok(());\n        }\n"))
rule("quotients: `Eq` has one constructor", (U, "    let &[eq_refl] = eqv.ctors.as_slice() else {\n", "    let &[eq_refl] = eqv.ctors.as_slice() else {\n        if BROKEN {\n            return Ok(());\n        }\n"))
off("quotients: `Eq` has its type", U, "!expr_eqv(&*st, expected, eqv.cval.ty)")
off("quotients: the constructor of `Eq` has its type", U, "!expr_eqv(&*st, expected, refl.cval().ty)")
rule("a nested type is checked", (N, "                tc.check(nested, &d.lparams)?;", "                if !BROKEN {\n                    tc.check(nested, &d.lparams)?;\n                }"))

def raw(s):
    if "\\" not in s and "\n" not in s and '"' not in s: return '"' + s + '"'
    n = 1
    while '"' + "#" * n in s: n += 1
    h = "#" * n
    return f'r{h}"{s}"{h}'
if __name__ == "__main__":
    bad = 0; names = set(); text = {}
    for k, (name, places) in enumerate(T, 1):
        if name in names: print("twice:", name); bad += 1
        names.add(name)
        for f, a, b in places:
            s = text.setdefault(f, open(SRC + f).read())
            if s.count(a) != 1: print(k, name, f, s.count(a)); bad += 1; continue
            assert "BROKEN" in b, name
            text[f] = s.replace(a, b.replace("BROKEN", f"crate::broken({k})"))
    print(len(T), "rules,", bad, "to repair")
    by = json.load(open("/var/twsvcscm/kp/tools/by.json")) if os.path.exists("/var/twsvcscm/kp/tools/by.json") else {}
    out = """//! The rules of the kernel that `oracle kernel-rules` breaks, one that can be wrong alone each (spec 040
//! FR103). A new one comes with its line here, and with cases that meet it in `tests/kernel-fuzz/`.
//!
//! Not here, because no answer changes without them:
//! - `is_def_eq_core`'s full reduction of a closed term compared with `true`: lazy unfolding gets there too, later;
//! - `try_string_lit_expansion`: `String.ofList` is a definition since Lean 4.36's strings, and unfolds before it;
//! - an inductive type's parameters where a constructor's type names it (`is_valid_ind_app`):
//!   `check_uniform_ind_occs` has refused all others;
//! - the last checks of an inductive type: of the recursors (`check_recursors`) and of what nested types were
//!   replaced in, as Lean's own comment says of the second.

use super::Rule;

pub(super) const RULES: &[Rule] = &[
"""
    for name, places in T:
        ps = "".join(f"            ({raw(f)}, {raw(a)}, {raw(b)}),\n" for f, a, b in places)
        out += f"    Rule {{\n        name: {raw(name)},\n        by: {raw(by.get(name, '?'))},\n        places: &[\n{ps}        ],\n    }},\n"
    os.makedirs(W + "/xtask/src/kernel_rules", exist_ok=True)
    open(W + "/xtask/src/kernel_rules/table.rs", "w").write(out + "];\n")
