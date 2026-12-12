//! The persistent cache of solver answers (spec 028 FR8): one entry per problem, the proof's
//! bytes as the solver wrote them and a small text file of the rest. The key (a hash of the
//! problem, the solver's arguments and its version) is the caller's; this module only reads and
//! writes entries, so that a damaged or foreign file reads as a miss.

/// A solver's answer as `satQuery` returns it, with the proof file's bytes and how long the
/// search took (the cache answers only queries whose timeout that time fits).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// `None`: unsatisfiable; `Some(model)`: satisfiable, the model as the solver's witness line
    /// gives it (`v` or `-v` for each variable `v` in order).
    pub model: Option<Vec<i64>>,
    pub solve_ms: u64,
    pub proof: Vec<u8>,
}

const MAGIC: &str = "slean-sat-cache 1";

/// The metadata file's text for an answer whose proof has `proof_bytes` bytes (the proof goes to
/// its own file).
pub fn meta(model: Option<&[i64]>, solve_ms: u64, proof_bytes: usize) -> String {
    let mut s = format!("{MAGIC}\nsolve_ms {solve_ms}\n");
    match model {
        None => s.push_str("unsat\n"),
        Some(m) => {
            s.push_str("sat");
            for v in m {
                s.push(' ');
                s.push_str(&v.to_string());
            }
            s.push('\n');
        }
    }
    s.push_str(&format!("proof_bytes {proof_bytes}\n"));
    s
}

impl Entry {
    /// The metadata file's text.
    pub fn meta(&self) -> String {
        meta(self.model.as_deref(), self.solve_ms, self.proof.len())
    }

    /// The entry of a metadata file and a proof file; `None` for anything this module did not
    /// write (another format version, a truncated or damaged file, a proof of the wrong size).
    pub fn read(meta: &str, proof: Vec<u8>) -> Option<Entry> {
        let mut lines = meta.lines();
        if lines.next()? != MAGIC {
            return None;
        }
        let solve_ms = lines.next()?.strip_prefix("solve_ms ")?.parse().ok()?;
        let verdict = lines.next()?;
        let model = if verdict == "unsat" {
            None
        } else {
            let rest = verdict.strip_prefix("sat")?;
            let mut m = Vec::new();
            for w in rest.split(' ').filter(|w| !w.is_empty()) {
                m.push(w.parse::<i64>().ok()?);
            }
            Some(m)
        };
        let bytes: usize = lines.next()?.strip_prefix("proof_bytes ")?.parse().ok()?;
        if lines.next().is_some() || bytes != proof.len() {
            return None;
        }
        Some(Entry {
            model,
            solve_ms,
            proof,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Entry;

    /// spec 028 FR8: entries read back as written, and anything else reads as a miss.
    #[test]
    fn cache_entries_round_trip_or_miss() {
        let unsat = Entry {
            model: None,
            solve_ms: 1234,
            proof: b"a\x02\x00".to_vec(),
        };
        let sat = Entry {
            model: Some(vec![1, -2, 3, -4]),
            solve_ms: 7,
            proof: Vec::new(),
        };
        for e in [&unsat, &sat] {
            assert_eq!(Entry::read(&e.meta(), e.proof.clone()).as_ref(), Some(e));
        }
        let meta = unsat.meta();
        // A proof of another size, another format version, a cut file, a damaged line, more lines.
        assert_eq!(Entry::read(&meta, b"a".to_vec()), None);
        assert_eq!(
            Entry::read(&meta.replace("cache 1", "cache 2"), unsat.proof.clone()),
            None
        );
        assert_eq!(
            Entry::read(&meta[..meta.len() - 4], unsat.proof.clone()),
            None
        );
        assert_eq!(
            Entry::read(&sat.meta().replace("-2", "-x"), Vec::new()),
            None
        );
        assert_eq!(
            Entry::read(&format!("{meta}extra\n"), unsat.proof.clone()),
            None
        );
    }
}
