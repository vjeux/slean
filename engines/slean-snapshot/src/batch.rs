//! `slean verify-batch`'s input handling (spec 033): files grouped by their header.

/// A file's header as text, for grouping: its leading `module`, `prelude` and `import` lines
/// (whitespace normalized), comments and blank lines skipped, the first other line ending it.
/// Files with the same imports share a group.
pub fn header_key(code: &str) -> String {
    let mut key = vec![];
    let mut in_block_comment = 0usize;
    for line in code.lines() {
        let mut l = line.trim();
        if in_block_comment > 0 {
            match l.find("-/") {
                Some(e) => {
                    in_block_comment -= 1;
                    l = l[e + 2..].trim();
                }
                None => continue,
            }
        }
        if l.starts_with("/-") {
            if !l.contains("-/") {
                in_block_comment += 1;
            }
            continue;
        }
        if l.is_empty() || l.starts_with("--") {
            continue;
        }
        let first = l.split_whitespace().next().unwrap_or("");
        if matches!(first, "module" | "prelude" | "import" | "public" | "meta") {
            key.push(l.split_whitespace().collect::<Vec<_>>().join(" "));
        } else {
            break;
        }
    }
    key.join("\n")
}

/// Indices of `keys`' entries grouped by equal key, groups in order of first appearance.
pub fn group_by_key(keys: &[String]) -> Vec<(String, Vec<usize>)> {
    let mut groups: Vec<(String, Vec<usize>)> = vec![];
    for (i, k) in keys.iter().enumerate() {
        match groups.iter_mut().find(|(g, _)| g == k) {
            Some((_, v)) => v.push(i),
            None => groups.push((k.clone(), vec![i])),
        }
    }
    groups
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 033 FR2: files group by their header: imports in order, comments and blank lines
    /// skipped, the first command ending it.
    #[test]
    fn verify_batch_header_keys() {
        let a = "import Mathlib\nimport Std\n\ntheorem t : True := trivial\n";
        let b = "/- a comment\n  more -/\nimport Mathlib\n-- note\nimport  Std\ndef x := 1\n";
        assert_eq!(header_key(a), "import Mathlib\nimport Std");
        assert_eq!(header_key(a), header_key(b));
        assert_eq!(header_key("theorem t : True := trivial"), "");
        assert_ne!(header_key("import Lean\n#check 1"), header_key(a));
        assert_eq!(
            header_key("module\n\npublic import Lean\n\ndef x := 1"),
            "module\npublic import Lean"
        );
        let keys: Vec<String> = [a, "theorem u : True := trivial", b]
            .iter()
            .map(|c| header_key(c))
            .collect();
        assert_eq!(
            group_by_key(&keys),
            vec![
                ("import Mathlib\nimport Std".to_string(), vec![0, 2]),
                (String::new(), vec![1])
            ]
        );
    }
}
