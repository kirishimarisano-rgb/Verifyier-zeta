// Binary protocol frame header parser and checksum verifier (Zeta v0.4)
// Demonstrates: enum + exhaustive match, Array<u32>, struct, and verified bounds/overflow-free loop.

enum FrameKind {
    Ping,
    Data,
    Ack,
    Close,
}

struct FrameHeader {
    kind: FrameKind,
    flags: u32,
    payload_len: i64,
}

spec fn decode_kind(tag: u32) -> FrameKind {
    if tag == 0 {
        FrameKind::Ping
    } else {
        if tag == 1 {
            FrameKind::Data
        } else {
            if tag == 2 {
                FrameKind::Ack
            } else {
                FrameKind::Close
            }
        }
    }
}

spec fn kind_weight(k: FrameKind) -> int {
    match k {
        FrameKind::Ping => 1,
        FrameKind::Data => 2,
        FrameKind::Ack => 3,
        FrameKind::Close => 4,
    }
}

fn parse_header(buf: Array<u32>) -> FrameHeader
    requires {
        len(buf) >= 4;
        len(buf) <= 65536;
        buf[0] <= 3;
        buf[1] <= 255;
        (buf[2] as int) <= len(buf) - 4;
    }
    ensures {
        result.kind == decode_kind(buf[0]);
        result.flags == buf[1];
        result.payload_len == (buf[2] as int);
        0 <= result.payload_len && result.payload_len <= len(buf) - 4;
    }
;

fn frame_priority(k: FrameKind) -> i64
    requires { true; }
    ensures {
        result == kind_weight(k);
        1 <= result && result <= 4;
    }
;

spec fn sum_of(buf: Array<u32>, start: int, count: int) -> int
    requires { 0 <= start; 0 <= count; start + count <= len(buf); }
    decreases { count }
{
    if count == 0 { 0 } else { sum_of(buf, start, count - 1) + buf[start + count - 1] }
}

fn payload_checksum(buf: Array<u32>, payload_len: i64) -> i64
    requires {
        len(buf) >= 4;
        len(buf) <= 65536;
        0 <= payload_len && payload_len <= len(buf) - 4;
        forall |k: int| (4 <= k && k < 4 + payload_len) ==> (buf[k] <= 255);
    }
    ensures {
        result == sum_of(buf, 4, payload_len);
    }
;
