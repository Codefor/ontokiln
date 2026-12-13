//! Framing and publication order for the immutable Pack file.
use super::{FORMAT_VERSION, HEADER_BYTES};

pub(super) enum Event<'a> {
    Magic,
    Version(u32),
    Length(usize),
    Digest(&'a [u8]),
    Bytes(&'a [u8]),
    SyncFile,
    InstallNoReplace,
    SyncDirectory,
}

pub(super) trait Sink<E> {
    fn send(&mut self, event: Event<'_>) -> Result<(), E>;
}

pub(super) fn publish<E, F: Sink<E>>(temp: &mut F, body: &[u8]) -> Result<(), E> {
    temp.send(Event::Magic)?;
    temp.send(Event::Version(FORMAT_VERSION))?;
    temp.send(Event::Length(body.len()))?;
    temp.send(Event::Digest(body))?;
    temp.send(Event::Bytes(body))?;
    temp.send(Event::SyncFile)?;
    temp.send(Event::InstallNoReplace)?;
    temp.send(Event::SyncDirectory)
}

pub(super) trait Codec {
    fn part(bytes: &[u8], start: usize, end: usize) -> &[u8];
    fn magic(bytes: &[u8]) -> bool;
    fn little32(bytes: &[u8]) -> u32;
    fn little64(bytes: &[u8]) -> u64;
    fn matches(body: &[u8], digest: &[u8]) -> bool;
}

pub(super) enum Checked<'a> {
    Truncated,
    Magic,
    Version(u32),
    Length,
    Checksum,
    Body(&'a [u8]),
}

pub(super) fn verify<C: Codec>(bytes: &[u8]) -> Checked<'_> {
    if bytes.len() < HEADER_BYTES {
        return Checked::Truncated;
    }
    if !C::magic(C::part(bytes, 0, 8)) {
        return Checked::Magic;
    }
    let version = C::little32(C::part(bytes, 8, 12));
    if version != FORMAT_VERSION {
        return Checked::Version(version);
    }
    let body = C::part(bytes, HEADER_BYTES, bytes.len());
    let size = C::little64(C::part(bytes, 12, 20));
    if size != body.len() as u64 {
        return Checked::Length;
    }
    if !C::matches(body, C::part(bytes, 20, HEADER_BYTES)) {
        return Checked::Checksum;
    }
    Checked::Body(body)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Default)]
    struct Temp {
        fail: usize,
        calls: usize,
        committed: bool,
    }

    impl Sink<usize> for Temp {
        fn send(&mut self, event: Event<'_>) -> Result<(), usize> {
            self.calls += 1;
            assert!(matches!(
                (self.calls, event),
                (1, Event::Magic)
                    | (2, Event::Version(4))
                    | (3, Event::Length(3))
                    | (4, Event::Digest(b"abc"))
                    | (5, Event::Bytes(b"abc"))
                    | (6, Event::SyncFile)
                    | (7, Event::InstallNoReplace)
                    | (8, Event::SyncDirectory)
            ));
            if self.calls == self.fail {
                return Err(self.calls);
            }
            self.committed |= self.calls == 7;
            Ok(())
        }
    }

    #[test]
    fn failed_actions_stop_before_commit_except_for_directory_sync() {
        for fail in 1..=8 {
            let mut temp = Temp {
                fail,
                ..Default::default()
            };
            assert_eq!(publish(&mut temp, b"abc"), Err(fail));
            assert_eq!(temp.calls, fail);
            assert_eq!(temp.committed, fail == 8);
        }
        let mut temp = Temp::default();
        publish(&mut temp, b"abc").unwrap();
        assert!(temp.committed);
        assert_eq!(temp.calls, 8);
    }
}
