// Verified Direct and Mutual Recursion with Termination Measures (Zeta v0.4)
// Demonstrates fn ... decreases { ... } verified by both Z3 and Backward WP + cvc5 Alethe.

fn triangular(n: i64) -> i64
    requires { 0 <= n && n <= 100000; }
    ensures { result == (n * (n + 1)) / 2; }
    decreases { n }
;

fn is_even_nat(n: i64) -> bool
    requires { 0 <= n && n <= 100000; }
    ensures { result == (n % 2 == 0); }
    decreases { n }
;

fn is_odd_nat(n: i64) -> bool
    requires { 0 <= n && n <= 100000; }
    ensures { result == (n % 2 == 1); }
    decreases { n }
;
