// Fixed-Capacity RingBuffer & Frame Marker Parser Specification

struct RingBuffer {
    buf: Array<i64>,
    head: int,
    tail: int,
    count: int,
    cap: int,
}

spec fn rb_valid(rb: RingBuffer) -> bool {
    rb.cap > 0
    && len(rb.buf) == rb.cap
    && 0 <= rb.head && rb.head < rb.cap
    && 0 <= rb.tail && rb.tail < rb.cap
    && 0 <= rb.count && rb.count <= rb.cap
    && ((rb.head + rb.count) % rb.cap == rb.tail)
}

fn rb_push(mut rb: RingBuffer, val: i64) -> RingBuffer
    requires {
        rb_valid(rb);
        rb.count < rb.cap;
    }
    ensures {
        rb_valid(result);
        result.cap == old(rb.cap);
        result.head == old(rb.head);
        result.count == old(rb.count) + 1;
        result.buf[old(rb.tail)] == val;
    };

fn rb_peek_at(rb: RingBuffer, offset: int) -> i64
    requires {
        rb_valid(rb);
        0 <= offset;
        offset < rb.count;
    }
    ensures {
        result == rb.buf[(rb.head + offset) % rb.cap];
    };

fn rb_find_marker(rb: RingBuffer, marker: i64) -> int
    requires {
        rb_valid(rb);
    }
    ensures {
        result >= -1;
        result < rb.count;
        result >= 0 ==> rb.buf[(rb.head + result) % rb.cap] == marker;
        result == -1 ==> (forall |k: int| 0 <= k && k < rb.count ==> rb.buf[(rb.head + k) % rb.cap] != marker);
        (exists |k: int| 0 <= k && k < rb.count && rb.buf[(rb.head + k) % rb.cap] == marker) ==> result >= 0;
    };
