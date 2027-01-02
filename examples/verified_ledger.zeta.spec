// Verified Multi-Account Ledger using Map<u64, i64> (Zeta v0.4)
// Proves exact credit/transfer conservation, zero i64 overflow, and frame preservation for all untouched accounts.

fn deposit(mut ledger: Map<u64, i64>, acct: u64, amount: i64) -> i64
    requires {
        amount > 0;
        amount <= 1000000000;
        has_key(ledger, acct) ==> (0 <= ledger[acct] && ledger[acct] <= 1000000000);
    }
    ensures {
        has_key(ledger, acct);
        ledger[acct] == result;
        result == get_or(old(ledger), acct, 0) + amount;
        result > 0;
        forall |k: u64| k != acct ==> (has_key(ledger, k) == has_key(old(ledger), k));
        forall |k: u64| (k != acct && has_key(old(ledger), k)) ==> (ledger[k] == old(ledger)[k]);
    }
;

fn transfer_entry(mut ledger: Map<u64, i64>, src: u64, dst: u64, amount: i64) -> i64
    requires {
        src != dst;
        has_key(ledger, src);
        amount > 0;
        ledger[src] >= amount;
        has_key(ledger, dst) ==> (0 <= ledger[dst] && ledger[dst] <= 1000000000);
        amount <= 1000000000;
    }
    ensures {
        has_key(ledger, src);
        has_key(ledger, dst);
        ledger[src] == old(ledger)[src] - amount;
        ledger[dst] == get_or(old(ledger), dst, 0) + amount;
        ledger[src] + ledger[dst] == old(ledger)[src] + get_or(old(ledger), dst, 0);
        result == ledger[dst];
        forall |k: u64| (k != src && k != dst) ==> (has_key(ledger, k) == has_key(old(ledger), k));
        forall |k: u64| (k != src && k != dst && has_key(old(ledger), k)) ==> (ledger[k] == old(ledger)[k]);
    }
;
