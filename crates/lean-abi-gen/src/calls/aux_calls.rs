//! Checked imports of compiled declarations without a Lean type (`calls-aux.txt`, spec 016
//! FR14): specializations (`f._at_.g.spec_N`) and their `_redArg` forms, which a port must call to
//! behave exactly as the compiled code does. Their author gives the Rust signature (reviewed); the
//! generator checks it against the IR (the arguments, object or scalar, the handle's slots, the
//! result) and takes ownership from the IR's borrow flags, so a wrong line fails generation
//! instead of leaking or freeing twice.

use super::skeleton::IMPORT_HANDLES;
use slean_ir::types::IrType;

/// One `calls-aux.txt` line: `<module>: <declaration> = fn <name>(<params>) -> <result>`.
#[derive(Clone, Debug, PartialEq)]
pub struct AuxLine {
    pub module: String,
    pub decl: String,
    pub name: String,
    /// `(name, type)`, the handle (`&mut H`) first when there is one.
    pub params: Vec<(String, String)>,
    pub ret: String,
}

impl AuxLine {
    /// The generated item's name: `name` without its generic parameters (`f<T0: Value>` is `f`).
    pub fn item_name(&self) -> &str {
        self.name.split('<').next().unwrap_or("").trim()
    }
}

/// `s` split at the commas outside `<>`, `()` and `[]`.
fn split_top(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

/// The lines of a `calls-aux.txt` (`#` comments).
pub fn read_aux(text: &str) -> Result<Vec<AuxLine>, String> {
    let mut out = Vec::new();
    for l in text.lines().map(str::trim) {
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let bad = || format!("calls-aux.txt: `{l}` is not `Module: Decl = fn name(params) -> T`");
        let (module, rest) = l.split_once(": ").ok_or_else(bad)?;
        let (decl, sig) = rest.split_once(" = fn ").ok_or_else(bad)?;
        let open = sig.find('(').ok_or_else(bad)?;
        let close = sig.rfind(") -> ").ok_or_else(bad)?;
        let name = sig[..open].trim().to_string();
        let mut params = Vec::new();
        for p in split_top(&sig[open + 1..close]) {
            let (n, t) = p.split_once(':').ok_or_else(bad)?;
            params.push((n.trim().to_string(), t.trim().to_string()));
        }
        out.push(AuxLine {
            module: module.trim().to_string(),
            decl: decl.trim().to_string(),
            name,
            params,
            ret: sig[close + 5..].trim().to_string(),
        });
    }
    Ok(out)
}

/// spec 016 FR47: `text` (calls-aux.txt) without the entries `keep` rejects; comments, blank
/// lines and the kept entries stay as written, in order.
pub fn prune_aux(text: &str, keep: impl Fn(&AuxLine) -> bool) -> Result<String, String> {
    let mut out = String::new();
    for l in text.lines() {
        let t = l.trim();
        let kept = t.is_empty() || t.starts_with('#') || read_aux(t)?.first().is_none_or(&keep);
        if kept {
            out.push_str(l);
            out.push('\n');
        }
    }
    Ok(out)
}

fn rust_scalar(t: &str) -> bool {
    matches!(
        t,
        "u8" | "u16" | "u32" | "u64" | "usize" | "f32" | "f64" | "bool" | "char"
    )
}

/// The `import!` item of `line`, the declaration's C symbol `symbol` and its IR parameters
/// (`(type, borrowed)`, in compiled order) and result type, or why the line does not fit them.
pub fn aux_item(
    line: &AuxLine,
    symbol: &str,
    ir: &[(IrType, bool)],
    ir_ret: &IrType,
) -> Result<String, String> {
    let fail = |why: String| format!("calls-aux.txt: {}: {why}", line.decl);
    let ir: Vec<&(IrType, bool)> = ir.iter().filter(|(t, _)| *t != IrType::Void).collect();
    // The handle: the first parameter when it is `&mut H`, H one of the monad handles.
    let (handle, own) = match line.params.first() {
        Some((n, t)) if t.starts_with("&mut ") => {
            let base = t["&mut ".len()..]
                .rsplit("::")
                .next()
                .unwrap_or("")
                .split('<')
                .next()
                .unwrap_or("")
                .to_string();
            let own_count = line.params[1..].len();
            let Some((_, _, slots, roles)) = IMPORT_HANDLES
                .iter()
                .find(|(_, h, s, _)| *h == base && *s + own_count == ir.len())
                .or_else(|| IMPORT_HANDLES.iter().find(|(_, h, _, _)| *h == base))
            else {
                return Err(fail(format!("`{t}` is not a monad handle")));
            };
            (
                Some((n.clone(), t.clone(), *slots, *roles)),
                &line.params[1..],
            )
        }
        _ => (None, &line.params[..]),
    };
    let slots = handle.as_ref().map_or(0, |h| h.2);
    if ir.len() < slots {
        return Err(fail(format!(
            "{} IR arguments, fewer than the handle's {slots}",
            ir.len()
        )));
    }
    let (own_ir, slot_ir) = ir.split_at(ir.len() - slots);
    // A scalar slot is a scalar reader's value (`s` in the handle's roles, spec 016 FR25), passed
    // unboxed; every other slot is an object.
    let roles = handle.as_ref().map_or("", |h| h.3).as_bytes();
    if let Some((k, (t, _))) = slot_ir
        .iter()
        .enumerate()
        .find(|(k, (t, _))| t.is_scalar() != (roles.get(*k) == Some(&b's')))
    {
        return Err(fail(format!(
            "{t:?} in the handle's slot {k}, whose role is `{}`",
            roles.get(k).map_or('?', |r| *r as char)
        )));
    }
    let real: Vec<&&(IrType, bool)> = own_ir
        .iter()
        .filter(|(t, _)| *t != IrType::Erased)
        .collect();
    if real.len() != own.len() {
        return Err(fail(format!(
            "{} arguments given, the IR has {} (besides erased ones and the handle's)",
            own.len(),
            real.len()
        )));
    }
    let mut params = Vec::new();
    if let Some((n, t, _, _)) = &handle {
        params.push(format!("{n}: {t}"));
    }
    let mut call = Vec::new();
    let mut given = own.iter();
    for (t, borrowed) in own_ir {
        if *t == IrType::Erased {
            call.push("_".to_string());
            continue;
        }
        let (n, ty) = given.next().expect("counted above");
        let ty = ty.trim_start_matches('&').trim();
        if rust_scalar(ty) != t.is_scalar() {
            return Err(fail(format!("`{n}: {ty}`, but the IR argument is {t:?}")));
        }
        if *borrowed && !t.is_scalar() {
            params.push(format!("{n}: &{ty}"));
        } else {
            params.push(format!("{n}: {ty}"));
        }
        call.push(n.clone());
    }
    if rust_scalar(&line.ret) != ir_ret.is_scalar() {
        return Err(fail(format!(
            "result `{}`, but the IR result is {ir_ret:?}",
            line.ret
        )));
    }
    if handle.is_some() {
        let owned: Vec<String> = slot_ir
            .iter()
            .enumerate()
            .filter(|(_, (t, b))| !b && !t.is_scalar())
            .map(|(k, _)| k.to_string())
            .collect();
        let scalar: Vec<String> = slot_ir
            .iter()
            .enumerate()
            .filter(|(_, (t, _))| t.is_scalar())
            .map(|(k, _)| k.to_string())
            .collect();
        let owned = if owned.is_empty() {
            String::new()
        } else {
            format!(" owned({})", owned.join(", "))
        };
        let scalar = if scalar.is_empty() {
            String::new()
        } else {
            format!(" scalar({})", scalar.join(", "))
        };
        call.push(format!("m..{slots}{owned}{scalar}"));
        if params[0].split(':').next() != Some("m") {
            return Err(fail("the handle parameter is named `m`".into()));
        }
    }
    Ok(format!(
        "    /// `{}` (calls-aux.txt)\n    pub fn {}({}) -> {} = \"{symbol}\"({});\n",
        line.decl,
        line.name,
        params.join(", "),
        line.ret,
        call.join(", ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn line(sig: &str) -> AuxLine {
        read_aux(&format!("M: f._at_.g.spec_0._redArg = fn {sig}"))
            .unwrap()
            .remove(0)
    }

    /// spec 016 FR14: ownership comes from the IR (a borrowed object becomes `&T`), the handle's
    /// slots are counted and passed as `m..N`.
    #[test]
    fn aux_item_takes_ownership_from_the_ir() {
        let l = line(
            "throw_core(m: &mut lean_types::monad::CoreM<'_>, n: Name, e: Expr) -> core::result::Result<lean_obj::Obj, Exception>",
        );
        let ir = [
            (IrType::Object, false),
            (IrType::Object, true),
            (IrType::Object, true),
            (IrType::Object, true),
        ];
        let item = aux_item(&l, "l_f", &ir, &IrType::Object).unwrap();
        assert!(
            item.contains(
                "pub fn throw_core(m: &mut lean_types::monad::CoreM<'_>, n: Name, e: &Expr)"
            ),
            "{item}"
        );
        assert!(item.contains("= \"l_f\"(n, e, m..2);"), "{item}");
    }

    /// spec 016 FR25: a scalar reader's slot (`DocM`'s suggestion mode, role `s`) is a scalar in
    /// the IR and is passed `scalar(k)`; a scalar elsewhere among the slots fails generation.
    #[test]
    fn aux_item_passes_a_scalar_readers_slot_unboxed() {
        let l = line(
            "log(m: &mut lean_types::monad::DocM<'_>, msg: MessageData) -> core::result::Result<lean_obj::Obj, Exception>",
        );
        let mut ir = vec![(IrType::Object, false), (IrType::UInt8, false)];
        ir.extend(std::iter::repeat_n((IrType::Object, true), 8));
        let item = aux_item(&l, "l_f", &ir, &IrType::Object).unwrap();
        assert!(item.contains("= \"l_f\"(msg, m..9 scalar(0));"), "{item}");
        let mut bad = vec![(IrType::Object, false), (IrType::Object, true)];
        bad.extend(std::iter::repeat_n((IrType::Object, true), 7));
        bad.push((IrType::UInt8, false));
        assert!(aux_item(&l, "l_f", &bad, &IrType::Object).is_err());
    }

    /// spec 016 FR14: a line that does not fit the IR fails generation.
    #[test]
    fn aux_item_refuses_lines_that_do_not_fit() {
        let ir = [(IrType::Object, false), (IrType::UInt8, false)];
        // An argument count other than the IR's.
        assert!(aux_item(&line("f(a: Name) -> Name"), "l_f", &ir, &IrType::Object).is_err());
        // An object where the IR has a scalar.
        assert!(
            aux_item(
                &line("f(a: Name, b: Name) -> Name"),
                "l_f",
                &ir,
                &IrType::Object
            )
            .is_err()
        );
        // A scalar result where the IR returns an object.
        assert!(
            aux_item(
                &line("f(a: Name, b: u8) -> bool"),
                "l_f",
                &ir,
                &IrType::Object
            )
            .is_err()
        );
        // More handle slots than IR arguments.
        assert!(
            aux_item(
                &line("f(m: &mut lean_types::monad::MetaM<'_>) -> Name"),
                "l_f",
                &ir,
                &IrType::Object
            )
            .is_err()
        );
        // The fitting line.
        assert!(
            aux_item(
                &line("f(a: Name, b: u8) -> Name"),
                "l_f",
                &ir,
                &IrType::Object
            )
            .is_ok()
        );
    }

    /// spec 016 FR14: erased arguments are passed as `_` and need no Rust parameter.
    #[test]
    fn aux_item_passes_erased_arguments() {
        let ir = [(IrType::Erased, false), (IrType::Object, false)];
        let item = aux_item(&line("f(a: Name) -> Name"), "l_f", &ir, &IrType::Object).unwrap();
        assert!(item.contains("= \"l_f\"(_, a);"), "{item}");
    }

    /// spec 016 FR47: `--prune` drops the calls-aux entries nothing reaches and keeps the rest,
    /// the comments and the blank lines as written.
    #[test]
    fn prune_aux_drops_unreached_entries() {
        let text = "# header\n\nA.B: A.f._at_.g.spec_0 = fn used(a: Name) -> Name\nA.B: A.h._at_.g.spec_1 = fn dead(a: Name) -> Name\n  # indented note\nA.C: A.k = fn kept(m: &mut lean_types::monad::MetaM<'_>) -> Name\n";
        let out = prune_aux(text, |l| l.name != "dead").unwrap();
        assert_eq!(
            out,
            "# header\n\nA.B: A.f._at_.g.spec_0 = fn used(a: Name) -> Name\n  # indented note\nA.C: A.k = fn kept(m: &mut lean_types::monad::MetaM<'_>) -> Name\n"
        );
        assert!(prune_aux("not an entry\n", |_| true).is_err());
        // A generic entry is reached by its name without the generic parameters.
        let generic = &read_aux("A.B: A.t._at_.g.spec_0 = fn throw_at<T0: lean_obj::Value>(m: &mut lean_types::monad::MetaM<'_>) -> T0").unwrap()[0];
        assert_eq!(generic.item_name(), "throw_at");
    }
}
