//! Step 125 (spec 002 FR29, spec 031 FR46): a module's trace says of its inputs what stock Lake's says.

use std::path::Path;

/// A package with a no-break space in its name, whose module imports another and has options: what the two modules'
/// traces say of their inputs, slean's (`SLEAN_PACK=0`, so that the traces are files) against stock's: what is wrong.
/// (Lake writes such a name without parentheses, as `Char.isWhitespace` doesn't take the space for one.)
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said_by = |side: &str, lake: &Path, env: &[(&str, &str)]| -> Result<_, String> {
        let ws = scratch.join(side);
        let toml = "name = \"«a\u{a0}b»\"\nmoreLeanArgs = [\"-DmaxRecDepth=600\"]\n[leanOptions]\nautoImplicit = false\n[[lean_lib]]\nname = \"A\"\n";
        for (name, text) in [
            ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
            ("lakefile.toml", toml),
            ("A.lean", "import A.B\ndef a := b\n"),
            ("A/B.lean", "module\npublic def b := 2\n"),
        ] {
            super::write(&ws.join(name), text)?;
        }
        let built = super::run_in(&ws, lake, &["build", "A"], env)?;
        if built.code != 0 {
            return Err(format!("{side}: {}{}", built.out, built.err));
        }
        ["A.trace", "A/B.trace"]
            .map(|t| {
                let path = ws.join(".lake/build/lib/lean").join(t);
                let text =
                    std::fs::read_to_string(&path).map_err(|e| format!("{side}, {t}: {e}"))?;
                let text = text.replace(&*ws.to_string_lossy(), "<ws>");
                let of: serde_json::Value =
                    serde_json::from_str(&text).map_err(|e| format!("{side}, {t}: {e}"))?;
                Ok(format!("{t}: {:#}", of["inputs"]))
            })
            .into_iter()
            .collect::<Result<Vec<String>, String>>()
    };
    let stock = said_by("stock", &super::reference_lake()?, &[super::REFERENCE])?;
    if !stock[0].contains("Package.id?: (some a\u{a0}b)") {
        return Err(format!(
            "stock Lake's trace says no such name: {}",
            stock[0]
        ));
    }
    let own = said_by("own", lake, &[sysroot, ("SLEAN_PACK", "0")])?;
    let both = own.iter().zip(&stock);
    let other = both.filter(|(own, stock)| own != stock);
    Ok(other
        .map(|(own, stock)| format!("slean's {own}\nstock Lake's {stock}"))
        .collect())
}
