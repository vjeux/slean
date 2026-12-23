//! What the system says of an error.

/// The C library's words for `e` (`strerror`), as Lean's own runtime puts them into the messages it writes by
/// hand ("failed to open file 'x': No such file or directory"). An `IO.Error` has other words, libuv's
/// (slean-rt-core `decode_io_error`). An error without a number says what it says.
pub fn text(e: &std::io::Error) -> String {
    let said = e.to_string();
    let number = e.raw_os_error().map(|n| format!(" (os error {n})"));
    match number.and_then(|n| said.strip_suffix(&n).map(str::to_string)) {
        Some(words) => words,
        None => said,
    }
}

#[cfg(test)]
mod tests {
    /// spec 006 FR18: a system error's words are the C library's, without Rust's number behind them. (The words
    /// are POSIX's, the same in glibc and on macOS.)
    #[cfg(unix)]
    #[test]
    fn a_system_error_has_the_c_library_s_words() {
        for (number, words) in [
            (1, "Operation not permitted"),
            (2, "No such file or directory"),
            (13, "Permission denied"),
            (17, "File exists"),
        ] {
            let e = std::io::Error::from_raw_os_error(number);
            assert_eq!(super::text(&e), words);
        }
        let own = std::io::Error::other("cut short (os error 2)");
        assert_eq!(super::text(&own), "cut short (os error 2)");
    }
}
