//! spec 031 FR23: `lake build` in a terminal as Lake shows it there (`Lake/Build/Run.lean`'s monitor
//! with `useAnsi`, `Lake/Util/Log.lean`): a job is reported only with output (or canceled), its
//! caption in bold color by its log's level, without its time unless verbose, its log entries'
//! levels in color; and while jobs run, a spinner line of them, rewritten every 100 ms and cleared
//! before anything else is printed. `--ansi` and `--no-ansi` force the mode; by default it is on
//! when standard output is a terminal (`AnsiMode.auto`).
//!
//! The reports are written as in Lake's plain mode and [`render`] turns them into the terminal's,
//! so both modes report the same jobs from the same code.

use std::io::Write;
use std::sync::Mutex;

/// `Ansi.chalk`: `text` in bold, in the ANSI color `color`, then every attribute reset.
pub fn chalk(color: &str, text: &str) -> String {
    format!("\x1b[1;{color}m{text}\x1b[m")
}

/// `Ansi.resetLine`: clears the current line and returns to its start.
pub const RESET_LINE: &str = "\x1b[2K\r";

/// `Monitor.spinnerFrames`.
pub const SPINNER: [char; 8] = ['⣾', '⣷', '⣯', '⣟', '⡿', '⢿', '⣻', '⣽'];

const ICONS: [char; 5] = ['✔', '⚠', '✖', 'ℹ', '⊘'];

/// `LogLevel.ansiColor` of a log entry's level.
fn level_color(level: &str) -> Option<&'static str> {
    match level {
        "trace" | "info" => Some("34"),
        "warning" => Some("33"),
        "error" => Some("31"),
        _ => None,
    }
}

/// A job report's caption line (`{icon} [k/N] …`): its icon.
fn caption_icon(line: &str) -> Option<char> {
    let mut chars = line.chars();
    let icon = chars.next()?;
    let rest = chars.as_str().strip_prefix(" [")?;
    let (counts, _) = rest.split_once(']')?;
    let (k, n) = counts.split_once('/')?;
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    (ICONS.contains(&icon) && digits(k) && digits(n)).then_some(icon)
}

/// The caption without its job's time (`formatTime`: ` (12ms)`, ` (1.5s)`, ` (12s)`).
fn without_time(line: &str) -> &str {
    let Some(body) = line.strip_suffix(')') else {
        return line;
    };
    let Some((head, time)) = body.rsplit_once(" (") else {
        return line;
    };
    let num = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let is_time = time.strip_suffix("ms").is_some_and(num)
        || time.strip_suffix('s').is_some_and(|t| {
            num(t)
                || t.split_once('.')
                    .is_some_and(|(a, b)| num(a) && b.len() == 1 && num(b))
        });
    if is_time { head } else { line }
}

/// Lake's plain-mode report text as its ANSI mode shows it: a job's caption line is dropped when no
/// line of output follows it (Lake shows a job without output only in plain mode) unless it was
/// canceled, loses its time unless `verbose` (`showTime`), and is colored by its icon (its log's
/// level: green when it has no output, yellow when canceled); a log entry's `level:` is colored
/// by its level; other lines are kept as they are.
pub fn render(text: &str, verbose: bool) -> String {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let mut out = String::with_capacity(text.len() + 32);
    for (k, line) in lines.iter().enumerate() {
        let (body, nl) = match line.strip_suffix('\n') {
            Some(b) => (b, "\n"),
            None => (*line, ""),
        };
        if let Some(icon) = caption_icon(body) {
            let has_output = lines
                .get(k + 1)
                .is_some_and(|next| caption_icon(next.trim_end_matches('\n')).is_none());
            if !has_output && icon != '⊘' {
                continue;
            }
            let color = match icon {
                '✖' => "31",
                '⚠' | '⊘' => "33",
                'ℹ' => "34",
                _ => "32",
            };
            let caption = if verbose { body } else { without_time(body) };
            out.push_str(&chalk(color, caption));
            out.push_str(nl);
            continue;
        }
        match body.split_once(": ") {
            Some((level, msg)) if let Some(color) = level_color(level) => {
                out.push_str(&chalk(color, &format!("{level}:")));
                out.push(' ');
                out.push_str(msg);
                out.push_str(nl);
            }
            _ => out.push_str(line),
        }
    }
    out
}

/// Whether a spinner line is on the terminal now, to be cleared before the next output.
static LINE_SHOWN: Mutex<bool> = Mutex::new(false);

/// Writes `text` to `out` (the build's standard stream), first clearing a spinner line if one is
/// shown (`resetCtrl`).
pub fn write(out: &mut dyn Write, text: &str) {
    let mut shown = LINE_SHOWN.lock().unwrap_or_else(|e| e.into_inner());
    if *shown && !text.is_empty() {
        let _ = out.write_all(RESET_LINE.as_bytes());
        *shown = false;
    }
    let _ = out.write_all(text.as_bytes());
    let _ = out.flush();
}

/// `renderProgress`: the spinner line for `running` jobs (the newest last) out of `done` of
/// `total`, replacing the shown one; nothing when no job runs.
pub fn progress(out: &mut dyn Write, frame: usize, done: usize, total: usize, running: &[String]) {
    let Some(newest) = running.last() else {
        return;
    };
    let caption = format!("Running {newest} (+ {} more)", running.len() - 1);
    let mut shown = LINE_SHOWN.lock().unwrap_or_else(|e| e.into_inner());
    let _ = write!(
        out,
        "{RESET_LINE}{} [{done}/{total}] {caption}",
        SPINNER[frame % SPINNER.len()]
    );
    let _ = out.flush();
    *shown = true;
}

/// Clears a spinner line left on the terminal (the monitor's last `resetCtrl`).
pub fn finish(out: &mut dyn Write) {
    write(out, "");
    let mut shown = LINE_SHOWN.lock().unwrap_or_else(|e| e.into_inner());
    if *shown {
        let _ = out.write_all(RESET_LINE.as_bytes());
        let _ = out.flush();
        *shown = false;
    }
}

/// The captions of the jobs running now, in the order they started.
#[derive(Default)]
pub struct Running(Mutex<Vec<String>>);

impl Running {
    /// Notes `caption` running until the guard drops.
    pub fn start(&self, caption: String) -> RunningGuard<'_> {
        self.0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(caption.clone());
        RunningGuard {
            running: self,
            caption,
        }
    }

    pub fn snapshot(&self) -> Vec<String> {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }
}

/// A job noted running by [`Running::start`].
pub struct RunningGuard<'a> {
    running: &'a Running,
    caption: String,
}

impl Drop for RunningGuard<'_> {
    fn drop(&mut self) {
        let mut v = self.running.0.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(k) = v.iter().rposition(|c| *c == self.caption) {
            v.remove(k);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR23: Lake's ANSI mode shows only jobs with output, colored by level, without
    /// their times unless verbose, and colors log entries' levels; other lines stay.
    #[test]
    fn reports_render_as_lakes_ansi_mode() {
        let plain = "✔ [1/9] Built A (10ms)\n\
                     ⚠ [3/9] Built B (1.5s)\n\
                     warning: B.lean:1:0: unused variable\n\
                     ✖ [5/9] Building C (12s)\n\
                     error: C.lean:2:4: Type mismatch\n  x\nhas type\n\
                     ✔ [6/9] Built Dep.A:c.o (with exports) (49ms)\n\
                     ⊘ [7/9] Canceled D\n\
                     Some required targets logged failures:\n- C\n";
        let want = format!(
            "{}\n{} B.lean:1:0: unused variable\n{}\n{} C.lean:2:4: Type mismatch\n  x\nhas type\n{}\nSome required targets logged failures:\n- C\n",
            chalk("33", "⚠ [3/9] Built B"),
            chalk("33", "warning:"),
            chalk("31", "✖ [5/9] Building C"),
            chalk("31", "error:"),
            chalk("33", "⊘ [7/9] Canceled D"),
        );
        assert_eq!(render(plain, false), want);
        // Verbose keeps the times; a job without output is still not shown.
        let v = render(
            "ℹ [2/4] Built E (3ms)\ntrace: .> lean E.lean\n✔ [3/4] Ran E:irArts\n",
            true,
        );
        assert_eq!(
            v,
            format!(
                "{}\n{} .> lean E.lean\n",
                chalk("34", "ℹ [2/4] Built E (3ms)"),
                chalk("34", "trace:")
            )
        );
        // A caption's own parentheses are not a time.
        assert_eq!(
            without_time("✔ [6/9] Built Dep.A:c.o (with exports)"),
            "✔ [6/9] Built Dep.A:c.o (with exports)"
        );
        assert_eq!(
            without_time("✔ [6/9] Built X (with exports) (1.2s)"),
            "✔ [6/9] Built X (with exports)"
        );
    }

    /// spec 031 FR23: the spinner line names the newest running job and how many more run, and
    /// the next output first clears it.
    #[test]
    fn the_spinner_line_is_cleared_before_output() {
        let mut out = Vec::new();
        progress(&mut out, 1, 3, 9, &["A".into(), "B".into()]);
        write(&mut out, "x\n");
        progress(&mut out, 2, 4, 9, &[]);
        finish(&mut out);
        assert_eq!(
            String::from_utf8(out).unwrap(),
            format!("{RESET_LINE}⣷ [3/9] Running B (+ 1 more){RESET_LINE}x\n")
        );
        let running = Running::default();
        {
            let _a = running.start("A".into());
            let _b = running.start("B".into());
            assert_eq!(running.snapshot(), ["A", "B"]);
        }
        assert!(running.snapshot().is_empty());
    }
}
