// Order lifecycle with escrowed payment and commission split (contract)
//
// State codes: 0 Created -> 1 Paid -> 2 Shipped -> 3 Settled
//                              \_____________\-> 4 Refunded (every captured cent returned)
// Amounts are integer cents. Rates are basis points: 10000 is 100%.

struct Order {
    id: u64,
    state: u32,
    amount: i64,
    captured: i64,
    refunded: i64,
}

struct Payout {
    merchant: i64,
    platform: i64,
    referrer: i64,
}

spec fn valid_order(o: Order) -> bool {
    o.state <= 4
    && 0 < o.amount && o.amount <= 1_000_000_000_000
    && 0 <= o.refunded && o.refunded <= o.captured
    && (o.state == 0 ==> o.captured == 0)
    && (o.state != 0 ==> o.captured == o.amount)
    && (o.state != 0 ==> ((o.state == 4) == (o.refunded == o.captured)))
}

spec fn valid_rates(fee_bps: int, referral_bps: int) -> bool {
    0 <= referral_bps && referral_bps <= fee_bps && fee_bps <= 10_000
}

// The share of `amount` at `bps`, rounded down to a whole cent.
spec fn share(amount: int, bps: int) -> int
    requires {
        amount >= 0;
        bps >= 0;
    }
{
    amount * bps / 10_000
}

spec fn same_identity(a: Order, b: Order) -> bool {
    a.id == b.id && a.amount == b.amount
}

// Collect the full amount. Anything but a freshly created order is refused and left untouched.
fn capture(mut o: Order) -> bool
    requires {
        valid_order(o);
    }
    ensures {
        valid_order(o);
        result == (old(o.state) == 0);
        result ==> same_identity(o, old(o)) && o.state == 1 && o.refunded == 0;
        !result ==> o == old(o);
    };

fn ship(mut o: Order) -> bool
    requires {
        valid_order(o);
    }
    ensures {
        valid_order(o);
        result == (old(o.state) == 1);
        result ==> same_identity(o, old(o)) && o.state == 2 && o.refunded == old(o.refunded);
        !result ==> o == old(o);
    };

// Refund part of the captured money before settlement. Over-refunding is refused, never clamped.
fn refund(mut o: Order, value: i64) -> bool
    requires {
        valid_order(o);
        value > 0;
    }
    ensures {
        valid_order(o);
        result == ((old(o.state) == 1 || old(o.state) == 2) && value <= old(o.captured) - old(o.refunded));
        result ==> same_identity(o, old(o)) && o.refunded == old(o.refunded) + value;
        result && o.refunded < o.captured ==> o.state == old(o.state);
        !result ==> o == old(o);
    };

// Split a net amount. The referrer is paid out of the platform fee, and rounding favours the merchant.
fn split_net(net: i64, fee_bps: i64, referral_bps: i64) -> Payout
    requires {
        0 <= net;
        net <= 1_000_000_000_000;
        valid_rates(fee_bps, referral_bps);
    }
    ensures {
        result.merchant + result.platform + result.referrer == net;
        result.referrer == share(net, referral_bps);
        result.platform + result.referrer == share(net, fee_bps);
        result.merchant >= 0;
        result.platform >= 0;
        result.referrer >= 0;
    };

fn settle(mut o: Order, fee_bps: i64, referral_bps: i64) -> Payout
    requires {
        valid_order(o);
        o.state == 2;
        valid_rates(fee_bps, referral_bps);
    }
    ensures {
        valid_order(o);
        same_identity(o, old(o));
        o.state == 3;
        o.refunded == old(o.refunded);
        result.merchant + result.platform + result.referrer + o.refunded == o.captured;
        result.referrer == share(o.captured - o.refunded, referral_bps);
        result.platform + result.referrer == share(o.captured - o.refunded, fee_bps);
        result.merchant >= 0;
        result.platform >= 0;
    };

// Index of the first order waiting for settlement, or -1.
fn next_to_settle(orders: Array<Order>) -> int
    ensures {
        result >= -1;
        result < len(orders);
        result >= 0 ==> orders[result].state == 2;
        result >= 0 ==> (forall |k: int| 0 <= k && k < result ==> orders[k].state != 2);
        result == -1 ==> (forall |k: int| 0 <= k && k < len(orders) ==> orders[k].state != 2);
    };
