// Binary search specification over a sorted Array<i64>

spec fn is_sorted(a: Array<i64>) -> bool {
    forall |i: int, j: int| 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
}

fn binary_search(a: Array<i64>, target: i64) -> int
    requires {
        is_sorted(a);
    }
    ensures {
        result >= -1;
        result < len(a);
        result >= 0 ==> a[result] == target;
        result == -1 ==> (forall |k: int| 0 <= k && k < len(a) ==> a[k] != target);
    };
