//! What stands behind a file's last piece: what's written down of its modules once the file is there, and again by later builds (Lake's records and what a
//! module asked of its imports, [`crate::lake_traces`]; while it's made, what it's made of, [`crate::made_of`]). It isn't part of what the file is: nobody
//! else's bytes change with it.
//!
//! Its length (u32), the first 16 bytes of its BLAKE3, and itself. One that was cut short, or that somebody is writing, is none. What comes behind that is what's
//! left of a longer one, and nobody's.
//!
//! Between the last piece and that a module's own file may have what its run has kept of its commands (spec 043 FR39, [`commands`]): `u32::MAX`, which is no length here,
//! then its length and its sum in the same way, and itself. Whoever made the file has put it there; it never changes, and only who builds the module again reads it.

use super::layout::{ARRAY_ROW, Array, FRONT_LENGTH_AT, HEAD, MAGIC, PIECE_ROW};
use std::io::{Error, ErrorKind, Result, Seek, SeekFrom, Write};

/// How long its head is.
const OWN_HEAD: usize = 4 + 16;

fn u32_at(b: &[u8], at: usize) -> Option<u32> {
    let b = b.get(at..at.checked_add(4)?)?;
    Some(u32::from_le_bytes(b.try_into().ok()?))
}

/// Where the pieces end of the file whose front is `front`: none where that says nothing sensible.
fn end_of_pieces(front: &[u8]) -> Option<u64> {
    let arrays = u32_at(front, 0)? as usize;
    let rows = front.get(4..)?.chunks_exact(ARRAY_ROW).take(arrays);
    let pieces = rows
        .filter(|row| row[0] == Array::Pieces as u8)
        .find_map(|row| {
            let (n, at) = (u32_at(row, 4)? as usize, u32_at(row, 8)? as usize);
            front.get(at..at.checked_add(n.checked_mul(PIECE_ROW)?)?)
        });
    let lengths = pieces?.chunks_exact(PIECE_ROW);
    let lengths = lengths.map(|p| u32_at(p, 0).map(u64::from));
    let all: u64 = lengths.sum::<Option<u64>>()?;
    all.checked_add((HEAD + front.len()) as u64)
}

/// How `file` is read from a place on, for who's asked below.
fn of_file(file: &std::fs::File) -> impl Fn(&mut [u8], u64) -> Result<()> + '_ {
    |to, at| slean_olean::file::read_whole_at(file, to, at)
}

/// Where the pieces end of a file of `size` bytes, which `read` reads from a place on: none where that's no file of this form.
fn begins(size: u64, read: impl Fn(&mut [u8], u64) -> Result<()>) -> Result<Option<u64>> {
    let mut head = [0; HEAD];
    if size < HEAD as u64 {
        return Ok(None);
    }
    read(&mut head, 0)?;
    let length = u32_at(&head, FRONT_LENGTH_AT).expect("a head is longer") as usize;
    if head[..8] != MAGIC || (HEAD + length) as u64 > size {
        return Ok(None);
    }
    let mut front = vec![0; length];
    read(&mut front, HEAD as u64)?;
    Ok(end_of_pieces(&front).filter(|end| *end <= size))
}

/// How what's kept of a module's commands begins: with no length that anything here has ([`with_head`]).
const COMMANDS: [u8; 4] = u32::MAX.to_le_bytes();

/// How long its head is.
const COMMANDS_HEAD: usize = COMMANDS.len() + OWN_HEAD;

/// How many bytes what's kept of a module's commands takes with its head, in a file of `size` bytes whose pieces end at `from`: 0 where there's nothing of the kind, or a part of it.
fn commands_take(size: u64, from: u64, read: impl Fn(&mut [u8], u64) -> Result<()>) -> Result<u64> {
    let mut head = [0; COMMANDS_HEAD];
    if size - from < COMMANDS_HEAD as u64 {
        return Ok(0);
    }
    read(&mut head, from)?;
    if !head.starts_with(&COMMANDS) {
        return Ok(0);
    }
    let length = u32_at(&head, COMMANDS.len()).expect("a head is longer");
    let all = COMMANDS_HEAD as u64 + u64::from(length);
    Ok(if all <= size - from { all } else { 0 })
}

/// What a run has kept of its module's commands in the file `file`, if it's whole.
pub(crate) fn commands(file: &std::fs::File) -> Result<Option<Vec<u8>>> {
    let size = file.metadata()?.len();
    let read = of_file(file);
    let Some(from) = begins(size, &read)? else {
        return Ok(None);
    };
    let take = commands_take(size, from, &read)?;
    if take == 0 {
        return Ok(None);
    }
    let mut all = vec![0; (take as usize) - COMMANDS.len()];
    read(&mut all, from + COMMANDS.len() as u64)?;
    Ok(whole(&all).map(<[u8]>::to_vec))
}

/// What stands behind a file's last piece.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Behind {
    Nothing,
    /// Somebody is writing it, or was stopped while they did.
    Part,
    Whole(Vec<u8>),
}

/// What stands behind the last piece of a file of `size` bytes, which `read` reads from a place on: none where that's no file of this form.
pub(crate) fn read(
    size: u64,
    read: impl Fn(&mut [u8], u64) -> Result<()>,
) -> Result<Option<Behind>> {
    let Some(from) = begins(size, &read)? else {
        return Ok(None);
    };
    let from = from + commands_take(size, from, &read)?;
    if from == size {
        return Ok(Some(Behind::Nothing));
    }
    // (nobody writes more: [`with_head`])
    let left = usize::try_from(size - from).unwrap_or(usize::MAX);
    let mut all = vec![0; left.min(OWN_HEAD + u32::MAX as usize)];
    let whole = match read(&mut all, from) {
        Ok(()) => whole(&all).map(|its| Behind::Whole(its.to_vec())),
        // (somebody has made it shorter meanwhile)
        Err(e) if e.kind() == ErrorKind::UnexpectedEof => None,
        Err(e) => return Err(e),
    };
    Ok(Some(whole.unwrap_or(Behind::Part)))
}

/// [`read`] of the file `file`.
pub(crate) fn of(file: &std::fs::File) -> Result<Option<Behind>> {
    let size = file.metadata()?.len();
    read(size, of_file(file))
}

/// [`read`] of the file `bytes`.
pub(crate) fn of_bytes(bytes: &[u8]) -> Option<Behind> {
    read(bytes.len() as u64, |to, at| copy(bytes, to, at)).ok()?
}

/// Fills `to` with what `bytes` has from `at` on.
fn copy(bytes: &[u8], to: &mut [u8], at: u64) -> Result<()> {
    let from = usize::try_from(at).ok();
    let from = from.and_then(|at| bytes.get(at..)?.get(..to.len()));
    to.copy_from_slice(from.ok_or(ErrorKind::UnexpectedEof)?);
    Ok(())
}

/// What's in `all`, which begins with its head.
fn whole(all: &[u8]) -> Option<&[u8]> {
    let length = u32_at(all, 0)? as usize;
    let its = all.get(OWN_HEAD..OWN_HEAD.checked_add(length)?)?;
    (slean_base::hash::digest(its)[..16] == all[4..OWN_HEAD]).then_some(its)
}

/// `what` with its head, as it stands there.
fn with_head(what: &[u8]) -> Result<Vec<u8>> {
    let length = u32::try_from(what.len())
        .ok()
        .filter(|n| n.to_le_bytes() != COMMANDS);
    let length = length.ok_or_else(|| Error::from(ErrorKind::FileTooLarge))?;
    let sum = slean_base::hash::digest(what);
    Ok([&length.to_le_bytes(), &sum[..16], what].concat())
}

/// Puts `what` behind the last piece of `file`, or behind what's kept of its commands, in the place of what was there: whether that's a file of this form.
pub(crate) fn write(file: &std::fs::File, what: &[u8]) -> Result<bool> {
    put(file, None, what)
}

/// [`write`] in a file that nobody else has yet, with `commands` before that, what the run of its module has kept of its commands.
pub(crate) fn write_with_commands(
    file: &std::fs::File,
    commands: &[u8],
    what: &[u8],
) -> Result<bool> {
    put(file, Some(commands), what)
}

fn put(file: &std::fs::File, commands: Option<&[u8]>, what: &[u8]) -> Result<bool> {
    let size = file.metadata()?.len();
    let read = of_file(file);
    let Some(end) = begins(size, &read)? else {
        return Ok(false);
    };
    let (from, mut all) = match commands {
        Some(commands) => (end, [&COMMANDS[..], &with_head(commands)?].concat()),
        None => (end + commands_take(size, end, &read)?, Vec::new()),
    };
    all.extend(with_head(what)?);
    let mut file = file;
    file.seek(SeekFrom::Start(from))?;
    file.write_all(&all)?;
    // (What's left of a longer one goes: `lean` leaves three times as much there as Lake then does. Windows keeps it while somebody has the file mapped, and no reader goes by it.)
    let _ = file.set_len(from + all.len() as u64);
    Ok(true)
}

/// The file `bytes` without what's behind its last piece: none where that's no file of this form.
pub(crate) fn without(mut bytes: Vec<u8>) -> std::result::Result<Vec<u8>, Vec<u8>> {
    match begins(bytes.len() as u64, |to, at| copy(&bytes, to, at)) {
        Ok(Some(end)) => {
            bytes.truncate(end as usize);
            Ok(bytes)
        }
        _ => Err(bytes),
    }
}

/// The file `bytes`, which ends with its last piece, or with what's kept of its commands ([`with_commands`]), and `what` behind it.
pub(crate) fn with(mut bytes: Vec<u8>, what: &[u8]) -> Result<Vec<u8>> {
    bytes.extend(with_head(what)?);
    Ok(bytes)
}
