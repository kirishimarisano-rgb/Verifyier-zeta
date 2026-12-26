// Bank transfer specification (i64 safe, non-negative, conservation of funds)

struct Accounts {
    from: i64,
    to: i64,
}

spec fn total_balance(a: Accounts) -> int {
    a.from + a.to
}

fn transfer(from: i64, to: i64, amount: i64) -> Accounts
    requires {
        from >= 0;
        to >= 0;
        amount >= 0;
        from >= amount;
        to + amount <= 9223372036854775807;
    }
    ensures {
        result.from == old(from) - amount;
        result.to == old(to) + amount;
        result.from >= 0;
        result.to >= 0;
        total_balance(result) == old(from) + old(to);
    };
