# Zeta 語言速查表

對應目前 `src/zeta/` 的實作。`tests/test_opus_audit_r2.py` 會執行本頁的程式碼：標為 `zeta` 的區塊必須驗證通過，標為 `zeta-reject` 的區塊必須被拒絕。改了語言規則，就要同步改這一頁。

## 1. 檔案

| 檔案 | 內容 | 誰可以改 |
|---|---|---|
| `x.zeta.spec` | 合約：`struct`、`spec fn`、以 `;` 結尾的 `fn` 宣告 | 只有規格作者，鎖定後不動 |
| `x.zeta.cases.json`（可選） | 黃金案例：由人確認過的輸入與正確答案，見第 13 節 | 只有規格作者，鎖定後不動 |
| `x.zeta.lock.json` | 合約 AST 的 SHA-256，可另含黃金案例的雜湊 | 只由 `zeta lock` 產生 |
| `x.zeta` | 逐字複製合約，再把 `;` 換成 `{ 函式本體 }` | 實作者 |

實作檔可以多加自己的輔助 `fn`，但每個都要有本體。流程固定是 `audit → lock → 實作 → monitor → verify → build`。

## 2. 完整範例

```zeta
struct Account {
    balance: i64,
    frozen: bool,
}

spec fn healthy(a: Account) -> bool {
    0 <= a.balance && a.balance <= 1_000_000_000
}

fn withdraw(mut a: Account, amount: i64) -> bool
    requires {
        healthy(a);
        0 < amount;
    }
    ensures {
        healthy(a);
        a.frozen == old(a.frozen);
        result == (!old(a.frozen) && amount <= old(a.balance));
        result ==> a.balance == old(a.balance) - amount;
        !result ==> a.balance == old(a.balance);
    }
{
    if a.frozen || amount > a.balance {
        return false;
    }
    a.balance = a.balance - amount;
    return true;
}
```

## 3. 型別與字面值

| 型別 | 說明 |
|---|---|
| `int` | 數學整數，沒有上下限 |
| `i64` `i32` `u64` `u32` | 固定位元；可執行程式裡的每一步運算都要證明不溢位 |
| `bool` | `true`、`false` |
| `Array<T>` | 長度固定的值；用 `len(a)` 取長度、`a[i]` 取元素 |
| `struct 名稱 { 欄位: 型別, }` | 不可遞迴 |
| `enum 名稱 { 甲, 乙 }` | 幾個名字之一，不帶資料。寫成 `名稱::甲`，用 `match` 分辨，見第 18 節 |
| `Map<K, V>` | 從鍵到值的對應。鍵只能是整數、`bool` 或 `enum`，見第 19 節 |

- 識別字只能用 ASCII。`old`、`len`、`result`、`has_key`、`get_or`、`remove` 是保留名稱。
- 整數只有十進位，可用底線分隔（`1_000_000`），最長 1000 位。沒有小數、十六進位或字串。
- 註解：`// 單行`，或可巢狀的 `/* 區塊 */`。註解內也不允許雙向控制字元與不可見換行。
- 陣列只能由字面值 `[1, 2]`、`[]` 或複製而來，沒有 `push`，長度不會改變。要表達佇列，用固定長度的陣列加上長度欄位，見 `examples/ring_buffer`。

**可執行程式不會自動轉型。** 不同整數型別要用 `as` 明確轉換，窄化時要證明數值放得下。沒有註記的 `let x = 1;` 是 `int`。

```zeta
fn widen(a: i32, b: i64) -> i64
    requires { 0 <= b; b <= 1000; }
    ensures { result == a + b; }
{
    return (a as i64) + b;
}
```

```zeta-reject
fn mixed(a: i32, b: i64) -> i64 requires { b == 0; } { return a + b; }
```

合約裡的整數一律當成數學整數，可以直接混用，也不會溢位：`ensures { result == a + b; }` 比較的是真正的和。

## 4. 運算子（由低到高）

| 運算子 | 備註 |
|---|---|
| `forall \|k: int\| …`、`exists \|i: int, j: int\| …` | 只能寫在合約；本體延伸到最右邊，後面還有條件時要加括號 |
| `==>` | 只能寫在合約，右結合 |
| `\|\|` | 短路 |
| `&&` | 短路 |
| `==` `!=` `<` `<=` `>` `>=` | **不能連寫**：`0 <= x < n` 是語法錯誤，寫成 `0 <= x && x < n` |
| `+` `-` | |
| `*` `/` `%` | `/` 向零截斷，`%` 與被除數同號 |
| `as` | 只能在整數型別間轉換 |
| 一元 `-` `!` | |
| `a[i]`、`s.f`、`f(x)` | |

```zeta
fn truncation() ensures {
    -7 / 2 == -3;
    -7 % 2 == -1;
    7 / -2 == -3;
    7 % -2 == 1;
} {}
```

需要「無條件進位」或「永遠非負的餘數」時，要自己寫出來，不要假設 `/` 會向下取整。

`if` 也可以當運算式：`let m: int = if a > b { a } else { b };`，兩邊都要有值。在 `if`、`while` 條件裡使用 struct 字面值要加括號：`if (S { ok: true }).ok { … }`。

## 5. 敘述

| 語法 | 規則 |
|---|---|
| `let x: T = e;`、`let mut x = e;` | 一定要給初值 |
| `x = e;`、`s.f = e;`、`a[i] = e;`、`s.a[i][j].f = e;` | 根變數必須是 `let mut` 或 `mut` 參數 |
| `if c { … } else if d { … } else { … }` | |
| `while c invariant { … } decreases { … } { … }` | `decreases` 必寫，且只有一個運算式 |
| `assert(e);`、`assert { e; f; }` | 由 Z3 證明，不會產生執行期程式 |
| `return e;`、`return;` | 函式最後一行也可以寫成不加 `;` 的運算式 |

- 有回傳值的函式，每條路徑都必須 `return`。
- 參數與 `let mut` 變數不能被遮蔽。
- 賦值、`let`、傳值參數與回傳都是**複製**，兩個變數不會共用同一個陣列。
- 遞迴的 `fn` 與 `spec fn` 要用 `decreases` 證明它會結束，見第 20 節。不支援遞迴的 `struct`。

## 6. `mut` 參數與呼叫位置

`mut` 參數會寫回呼叫端。會寫回的呼叫只能出現在四個位置，而且必須是**整個**運算式：

```zeta
fn bump(mut x: int, by: int) -> int
    ensures { x == old(x) + by; result == old(x); }
{
    let before: int = x;
    x = x + by;
    return before;
}

fn uses(mut total: int) -> int
    ensures { total == old(total) + 10; result == old(total) + 6; }
{
    bump(total, 1);                    // 1. 獨立敘述
    let mut seen: int = bump(total, 2);  // 2. let 的完整初值
    seen = bump(total, 3);             // 3. 賦值的完整右側
    seen = seen + 3;
    bump(total, 4);
    return seen;                       // 4. return bump(total, 4); 也可以
}
```

不能放在條件、算式、轉型、索引、陣列／struct 字面值或另一個呼叫的參數裡：

```zeta-reject
fn bump(mut x: int) -> int ensures { x == old(x) + 1; result == x; } { x = x + 1; return x; }
fn wrong(mut a: int) -> int { return bump(a) + 1; }
```

傳給 `mut` 參數的必須是**可變變數本身**，不能是 `a[0]`、`s.f` 或字面值；同一個變數不能同時傳給兩個 `mut` 參數。要改陣列元素，先取出、修改，再寫回：

```zeta
fn bump(mut x: int) ensures { x == old(x) + 1; } { x = x + 1; }
fn bump_first(mut a: Array<int>)
    requires { len(a) > 0; }
    ensures { len(a) == old(len(a)); a[0] == old(a[0]) + 1; }
{
    let mut first: int = a[0];
    bump(first);
    a[0] = first;
}
```

沒有回傳值的函式只能當獨立敘述呼叫。

## 7. 合約

- `requires` 是呼叫端的責任，`ensures` 是實作的責任。每個子句以 `;` 結尾，依序用「而且」連接。
- `result` 只能出現在 `ensures`。
- 在 `ensures` 裡，`mut` 參數的名字指的是**執行後**的值，`old(…)` 才是執行前的值。
- `old(…)` 只能用在 `ensures`、`invariant`、`assert`，裡面只能讀**入口參數與量詞變數**，不能讀區域變數或 `result`，也不能巢狀。
- 合約不能呼叫一般 `fn`；可執行程式不能呼叫 `spec fn`。
- 呼叫別的函式時，驗證器**只看它的合約**，不看本體。沒寫進 `ensures` 的事，呼叫端就不知道；沒提到的 `mut` 參數視為可能變成任何值。

`spec fn` 是單一運算式的純函式，可以有自己的 `requires` 與 `ensures`，每次使用都必須滿足 `requires`：

```zeta
spec fn share(amount: int, bps: int) -> int
    requires { amount >= 0; bps >= 0; }
{
    amount * bps / 10_000
}

fn fee(amount: i64, bps: i64) -> i64
    requires { 0 <= amount; amount <= 1_000_000_000; 0 <= bps; bps <= 10_000; }
    ensures { result == share(amount, bps); }
{
    return amount * bps / 10_000;
}
```

`spec fn` 的參數型別只當成整數，不會自動帶入 `i64` 之類的範圍；需要範圍就寫進 `requires`。

### 規格定義域：合約本身也不能越界

合約裡的索引、除數、`as` 轉型與 `spec fn` 前置條件都會檢查。讀不存在的元素不是「某個未知值」，而是錯誤：

```zeta-reject
fn f() ensures { [1, 2][99] == 0; } {}
```

保護方式有兩種。同一個子句內，把條件放在左邊（`==>`、`&&`、`||`、`if`）：

```zeta
fn first_or(a: Array<int>, fallback: int) -> int
    ensures {
        len(a) > 0 ==> result == a[0];
        len(a) == 0 ==> result == fallback;
    }
{
    if len(a) > 0 { return a[0]; }
    return fallback;
}
```

或者靠**前面的子句**。子句由左到右、由上到下解讀，後面可以依賴前面，反過來不行：

```zeta
fn get(a: Array<int>, i: int) -> int
    requires { 0 <= i; i < len(a); a[i] > 0; }
    ensures { result == a[i]; }
{ return a[i]; }
```

```zeta-reject
fn get(a: Array<int>, i: int) -> int
    requires { a[i] > 0; 0 <= i; i < len(a); }
    ensures { result == a[i]; }
{ return a[i]; }
```

量詞讀陣列時，範圍要寫成 `0 <= k && k < len(a) ==> …`（`forall`）或 `0 <= k && k < len(a) && …`（`exists`）。`invariant` 與 `decreases` 也適用同樣規則。

## 8. 迴圈

離開迴圈後，驗證器對迴圈內改過的變數只知道 `invariant` 與「條件已不成立」。沒改過的變數保持原樣。

```zeta
fn clear(mut a: Array<i64>)
    ensures {
        len(a) == old(len(a));
        forall |k: int| 0 <= k && k < len(a) ==> a[k] == 0;
    }
{
    let mut i: int = 0;
    while i < len(a)
        invariant {
            len(a) == old(len(a));
            0 <= i;
            i <= len(a);
            forall |k: int| 0 <= k && k < i ==> a[k] == 0;
        }
        decreases { len(a) - i }
    {
        a[i] = 0;
        i = i + 1;
    }
}
```

常漏的三項：計數器的上下界、被改陣列的長度、「已處理的部分都正確」。`decreases` 在迴圈條件成立時不可為負，而且每一輪都要嚴格變小。

不想自己想？`zeta suggest 檔案.zeta -o 新檔.zeta` 會試著補上：

1. 從迴圈條件、合約和變數猜出許多可能的不變量。
2. 實際跑程式，丟掉不成立的；也從執行紀錄找出 `left + 2 * half == n` 這類等式。
3. 用 Z3 證明剩下的，再刪掉證明用不到的。

程式本身寫錯時，它會直接給一組會出錯的輸入，而不是硬湊不變量。建議不需要被信任：寫檔之前會確認合約沒有變，並把整個新檔重新驗證一次。找不到證明就以失敗結束，不寫檔。

## 9. `zeta audit` 會擋下的合約

| 規則 | 意思 | 處理 |
|---|---|---|
| `CONTRADICTORY_PRECONDITION`、`CONTRADICTORY_SPEC_FN_PRECONDITION` | `requires` 互相矛盾，沒有任何合法輸入 | 修正條件 |
| `UNSATISFIABLE_POSTCONDITION` | 沒有任何輸出能滿足 `ensures` | 修正條件 |
| `SPEC_DOMAIN` | 合約可能越界、除以零、轉型超出範圍或違反 `spec fn` 前置條件 | 補守衛，注意順序 |
| `WEAK_CONTRACT` | 偷懶的實作（固定值、原樣回傳、什麼都不做）就能通過 | 把輸出和輸入的關係寫清楚 |
| `EMPTY_CONTRACT` | 沒有宣告任何 `fn` | 補上函式 |
| `…_SOLVER_UNKNOWN` | Z3 無法判定，**一律不算通過** | 簡化條件或縮小範圍 |

`WEAK_CONTRACT` 會搜尋所有常數，不只 0 與 1：`ensures { result >= 2; }` 會因為「永遠回傳 2」而被擋。沒有參數的函式，或把 `mut` 參數設成固定值的函式，如果合約已把輸出限定成唯一值，只會得到 `CONSTANT_CONTRACT` 提示，不會被擋。

只跑 `zeta audit` 時，擋不住「有寫但寫錯」的業務規則，也不會逐一檢查 struct 的每個欄位是否都有約束。第 13 節的三個合約插件會補上這兩塊：漏鎖的欄位、不唯一的答案，以及和人工案例不符的條件。業務規則本身對不對，仍然要靠人確認，第 14 節說明怎麼讓不懂 Zeta 的人來確認。

## 10. `zeta verify` 的失敗規則

| 規則 | 要證明什麼 |
|---|---|
| `postcondition`、`assert` | 條件在每條路徑上都成立 |
| `call_precondition` | 呼叫時滿足對方的 `requires` |
| `int_overflow` | 固定位元運算與 `as` 轉型不超出範圍，包含中間結果與無號減法 |
| `array_bounds`、`div_by_zero` | 索引在範圍內、除數不為零 |
| `map_key_present` | `m[k]` 的鍵一定在裡面 |
| `loop_invariant_entry`、`loop_invariant_preserve` | 不變量在進入前成立，且每一輪都保持 |
| `loop_decreases_missing`、`…_nonneg`、`…_strict` | 迴圈會結束 |
| `fn_decreases_nonneg`、`fn_decreases_strict` | 遞迴會結束 |
| `spec_domain` | 合約、`invariant` 或 `decreases` 沒有越界 |
| `contradictory_precondition` | `requires` 有合法輸入 |

每個失敗都附行號，能找到反例時也會附上具體數值。`unknown` 與逾時都算失敗。

## 11. 大小限制

運算式巢狀 128 層、區塊巢狀 64 層、`else if` 256 段；超過會得到明確的語法錯誤。單一函式的執行路徑超過 64 條後會自動合併，結果不變，但反例可能較少細節。兩個陣列 `==`，就是長度相同，而且每個位置的值都相同。

## 12. 呼叫產生的程式

| | Python | Rust |
|---|---|---|
| `int` | 任意精度 | 檢查式 `i64`，超出範圍會中止，`len` 也一樣（空的 struct 不占記憶體，陣列可以超過 2^63 個元素）；過大的常數可能無法編譯 |
| 固定位元整數 | `int`，不在執行期檢查 | 對應型別 |
| `Array<T>` | `list` | `Vec<T>` |
| `Map<K, V>` | `dict` | `BTreeMap<K, V>` |
| `enum` | 同名的 `Enum` 類別 | 同名的 `enum`，可以 `Copy` |
| `mut` 純量 | 傳 `_zeta_ref(值)`，再讀 `.value` | `&mut` |
| `mut` 陣列／`Map`／struct | 直接傳物件，會就地修改 | `&mut` |
| `mut` 聚合參數與回傳型別**相同** | 直接傳物件時只改副本；要看到寫回，改傳 `_zeta_ref(物件)` | 可傳值或 `&mut`；傳 `&mut` 才看得到寫回 |

```python
from counter import _zeta_ref, bump

x = _zeta_ref(5)
bump(x, 1)
assert x.value == 6
```

- 只有 Zeta 內部的呼叫證明過 `requires`。**外部呼叫端必須自己保證 `requires` 成立**，原函式不會再檢查。想在執行期檢查，就在建置時加 `--plugin boundary-guard`，再改為呼叫 `checked_<函式名>`（見第 13 節）。
- 名稱與目標語言衝突時會自動處理：Python 關鍵字加底線（`class` → `class_`），變數讓位給同名函式。Rust 產物一律用絕對路徑，因此可以宣告名為 `Vec`、`std`、`Option` 的 struct。
- 傳入的巢狀陣列不要讓兩列指向同一個 Python `list`；Zeta 的值沒有共用的概念。

## 13. 插件：可選的加強檢查

插件只會讓結果更嚴格。最後的判定是「核心通過，**而且**每個啟用的插件都通過」。當機、逾時、無法判定、輸入檔被改動，都算失敗。不加任何插件選項時，行為與速度和以前相同。

| 選項 | 用在 | 作用 |
|---|---|---|
| `--plugin 名稱` | `audit`、`lock`、`verify`、`build` | 啟用一個內建插件，可重複 |
| `--profile deep` | 同上 | 一次啟用 `frame-check` 與 `ambiguity-check` |
| `--cases 檔案` | `audit`、`lock`、`build` | 啟用 `golden-cases`；`monitor` 也接受這個選項，但只比對雜湊 |
| `--receipt 檔案`、`--receipt-md 檔案` | `build` | 啟用 `receipt` |
| `--review 檔案` | `audit`、`lock`、`build` | 啟用 `human-review`，可重複；`monitor` 也接受，只比對雜湊與簽章。見第 14 節 |
| `--sign-key 檔案` | `build` | 用建置系統的私鑰簽收據。見第 15 節 |
| `--external-plugin 指令` | `audit`、`lock`、`verify`、`build` | 執行外部檢查程式，可重複 |
| `--plugin-timeout-ms 毫秒` | 同上 | 每個插件各自的總時間，預設等於 `--timeout-ms`；第 14、16、17 節的插件較慢，預設 10 分鐘 |

### 合約插件

三者只看合約，不看實作。`lock` 啟用 `frame-check`、`ambiguity-check` 或外部插件時，會先要求核心稽核通過。

| 插件 | 問題 | 會擋下的結果 |
|---|---|---|
| `frame-check` | 輸入、回傳值與其他欄位都不變時，`mut` 參數的某個欄位能不能有兩種結果？ | `UNLOCKED_FIELD`、`FRAME_SOLVER_UNKNOWN` |
| `ambiguity-check` | 同一組輸入能不能有兩種合法結果（回傳值加 `mut` 後態）？ | `AMBIGUOUS_CONTRACT`、`AMBIGUITY_SOLVER_UNKNOWN` |
| `golden-cases` | 合約是否同意人工寫下的案例？ | `CASE_INPUT_REFUSED`、`CASE_OUTPUT_REFUSED`、`CASE_FORBIDDEN_ALLOWED`、`CASE_NOT_REJECTED`、`CASE_REJECTION_CHANGES_STATE`、`CASE_INVALID`、`CASE_UNDEFINED`、`CASE_SOLVER_UNKNOWN` |

- 每個反例都附具體的輸入與兩組結果，並且用原本的合約重新核對過。
- 幾個欄位互相綁定、但能一起變動時（例如只寫了 `p.x == p.y`），`frame-check` 只給 `COUPLED_FIELDS_UNLOCKED` 警告，不會擋；`ambiguity-check` 會擋。
- 有些合約是**故意**不唯一的，例如「找到任何一個符合的位置都可以」。這種合約過不了 `ambiguity-check`，要由提出需求的人確認後，不啟用這個插件。
- `zeta verify` 啟用時，檢查的是實作檔裡的全部函式，包含輔助函式。

### 黃金案例

```json
{
  "schema_version": "zeta-cases-v0.2",
  "cases": [
    {
      "name": "提款成功",
      "function": "withdraw",
      "inputs": {"a": {"balance": 100, "frozen": false}, "amount": 30},
      "expect": "accept",
      "expected_result": true,
      "expected_mut": {"a": {"balance": 70, "frozen": false}},
      "forbid_result": false
    },
    {
      "name": "餘額不足時拒絕，而且什麼都不改",
      "function": "withdraw",
      "inputs": {"a": {"balance": 100, "frozen": false}, "amount": 101},
      "expect": "reject",
      "expected_result": false
    },
    {
      "name": "金額是零，根本不該呼叫",
      "function": "withdraw",
      "inputs": {"a": {"balance": 100, "frozen": false}, "amount": 0},
      "expect": "reject"
    }
  ]
}
```

- `accept`：輸入必須滿足 `requires`，預期結果必須滿足 `ensures`。`inputs` 要列出全部參數；有回傳值就要寫 `expected_result`，有 `mut` 參數就要在 `expected_mut` 寫出全部後態。
- `forbid_result`：一個錯誤答案。不論 `mut` 後態是什麼，合約都必須拒絕它。只想記錄錯誤答案時，可以省略另外兩項。
- `reject`：輸入違反 `requires`；或是函式一定回傳 `false`，而且所有 `mut` 參數維持不變。寫了 `"expected_result": false` 就只接受後者。
- 整數、布林、struct、陣列分別對應 JSON 的整數、`true`／`false`、物件、陣列。不接受小數、多餘的欄位、缺少的欄位與超出型別範圍的數字。
- `zeta lock --cases` 會把案例的數量與雜湊寫進鎖檔。之後 `monitor` 或 `build` 帶 `--cases` 時，任一項不同就得到 `CASES_LOCK_MISMATCH`，鎖檔沒有案例則是 `CASES_NOT_LOCKED`。調整排版或順序不影響雜湊。

### 建置插件

**`boundary-guard`** 替合約裡的每個 `fn` 多產生一個 `checked_<函式名>`。它先檢查全部 `requires`，成立才呼叫原函式。

| | Python | Rust |
|---|---|---|
| 不成立 | `raise ValueError("Precondition violated: …")` | 回傳 `Err("Precondition violated: …")` |
| 成立 | 與原函式的回傳值相同 | `Ok(原函式的回傳值)` |
| 額外檢查 | 型別、固定位元範圍、`mut` 參數內是否共用同一個物件 | 由 Rust 型別系統保證 |

- 量詞必須看得出有限範圍，例如 `forall |k: int| lo <= k && k < hi ==> …`、`exists |k: int| lo <= k && k < hi && …`，或 `0 <= i && i <= j && j < len(a)`。看不出範圍時是 `GUARD_NOT_EXECUTABLE`，整個建置失敗，不會略過那一條。
- 每次呼叫最多檢查 50,000,000 個量詞值，超過就拒絕這次呼叫。Rust 端用檢查式 `i128` 計算，溢位也算拒絕。
- 名稱已被使用時是 `GUARD_NAME_COLLISION`。
- 守衛碼經過測試，但**不在證明範圍內**。它也不檢查 Rust 的 `int` 會不會超出 `i64`。

**`receipt`** 在所有關卡都通過後寫出 JSON（預設 `<輸出檔>.receipt.json`）與可選的 Markdown，內容包含 spec、lock、實作與產物的 SHA-256、每個函式證明了幾項義務、啟用了哪些插件，以及**沒有證明的事**：呼叫端必須保證的 `requires`、目標語言的限制、必須信任的元件。收據沒有簽章，核對方式是重新計算雜湊，或重新建置。

### 外部插件

指令不經過 shell，切分方式與 `--agent-cmd` 相同，但沒有占位符；字面的大括號要寫成 `{{` 與 `}}`。插件從標準輸入讀到一份 JSON，欄位是 `schema_version`、`command`、`timeout_ms`、`files`、`contract`、`report`，`build` 時另有 `artifact`。它必須以代碼 0 結束，並在標準輸出只印出：

```json
{"status": "FAIL", "findings": [{"rule": "NO_TRANSFER_LIMIT", "message": "轉帳沒有單筆上限", "function": "transfer"}]}
```

`findings` 的每一項要有 `rule` 與 `message`，可以另有 `severity`（`ERROR`、`WARNING`、`INFO`，沒寫就是 `ERROR`）、`function`、`line`、`col`、`evidence`。只要有一項 `ERROR`，寫 `PASS` 也算失敗。

| 失敗原因 | 規則 |
|---|---|
| 選項組合或插件名稱不合法，整個指令不會執行 | `PLUGIN_CONFIG_INVALID` |
| 指令寫錯、無法啟動 | `PLUGIN_CMD_INVALID`、`PLUGIN_LAUNCH_FAILED` |
| 逾時、非零結束、輸出不合格式 | `PLUGIN_TIMEOUT`、`PLUGIN_NONZERO_EXIT`、`PLUGIN_BAD_OUTPUT` |
| 改動輸入檔或輸出檔 | `INPUT_CHANGED`、`PLUGIN_WROTE_OUTPUT` |
| 輸出路徑已存在，但無法讀取或不是一般檔案（例如資料夾、符號連結），插件不會執行 | `PLUGIN_OUTPUT_UNREADABLE` |
| 回報 `FAIL`，但沒有列出任何 `ERROR` | `PLUGIN_REPORTED_FAIL` |
| 內建插件當機，或回傳的不是發現清單 | `PLUGIN_CRASHED`、`PLUGIN_BAD_RESULT` |

前面的關卡已經失敗時，還沒執行的插件會記為 `SKIPPED`，並附上 `PLUGIN_SKIPPED` 說明原因。

啟用任何插件後，`--json` 會多出 `plugins`：每個插件的 `name`、`status`（`PASS`、`FAIL`、`SKIPPED`）、`findings` 與 `details`。`audit` 和 `verify` 另有 `core_status`，表示核心自己的判定。

外部插件以你的帳號權限執行，不是沙箱。只使用你信任的程式。

## 14. 請人審計合約，而不必讀懂合約

證明只保證「程式符合合約」。合約把 `<=` 寫成 `<`，證明照樣通過。這一節讓提出需求的人找出這種錯，過程中看不到任何 Zeta 語法。

```text
zeta review ask   my.zeta.spec --reviewer 小明 -o 小明.html      # 1. 產生一個網頁，離線可開
                                                                  # 2. 小明作答，下載 my.小明.zeta.review.json
zeta review check my.zeta.spec --review my.小明.zeta.review.json  # 3. 回答和合約對得上嗎？
zeta lock         my.zeta.spec --review my.小明.zeta.review.json  # 4. 鎖檔記住這份回答
```

網頁裡都是具體的情境，例如「訂單已付款 500 元，現在要退 501 元。這些資料合理嗎？之後會變成怎樣？」有九種題目：

| 題型 | 問什麼 | 用途 |
|---|---|---|
| `case` | 這些輸入可以接受嗎？結果是什麼？請自己填 | 大部分的錯誤 |
| `choice` | 這幾種結果，哪些是對的？ | 合約允許一種以上的結果時 |
| `limit` | 其他條件不變，這個數字最小和最大可以是多少？中間有例外嗎？ | 邊界寫錯，不論差一還是差十倍 |
| `reach` | 這些代碼，哪些可能出現？ | 漏掉或多出狀態 |
| `matters` | 這些資料裡，只有哪一項不同時結果會不同？ | 合約從頭到尾沒提到的規則 |
| `changes` | 處理之後，哪些資料有可能變得跟原本不一樣？ | 合約說「永遠不變」，其實有例外 |
| `decides` | 只有哪一項不同時，系統的**回覆**（或處理後的某一項資料）會不同？ | 一次決定好幾件事的函式，其中一件少了規則 |
| `compared` | 哪些資料要互相對照，才知道資料合不合理？ | 單獨看都合理、合在一起才不合理的條件 |
| `span` | 其他都不變，這一項是哪些值時，答案還會是「是」（或還會是「2：自動通過」）？ | 合約用到這項資料，但少了一條規則，或少了例外 |

**工具怎麼選題。** 它先造出許多「幾乎一樣但寫錯一處」的合約，再找出會讓兩者答案不同的情境，最後挑出最少的題目。所以通過審計的意思很明確：每一份近似的錯誤合約，都被某個回答排除，或由 Z3 證明意思相同。

工具會造的錯誤包括：比較差一格、常數差一、條件少一半、用錯欄位、少了限制或承諾，還有幾種只在數字剛好是 0 時看不出來的錯誤：少加一筆金額（`新貸款 <= 收入 * 10`，忘了舊債）、該寫金額卻寫了 0（「不夠就一件都不給」還是「有多少給多少」）、每滿一階的那一格（剛好滿 24 個月算不算）。邊界題會挑每一筆金額都不是 0 的例子。代碼只寫了 `mode <= 3` 也知道有四種，合約沒提到的那幾種一樣會問。

**忘了寫的規則也問得到。** 「未滿 18 歲不能買」如果沒人寫進合約，其他題目裡的年齡只是背景，看起來都很正常。`matters` 直接問每一項資料，有三種答案：

| 回答 | 什麼時候和合約衝突 |
|---|---|
| 結果可能不同 | 合約裡這一項從來不影響結果，即使合約有檢查它合不合理 |
| 有些值不能用，除此之外沒差 | 合約接受所有的值，或它其實會影響結果 |
| 沒差 | 它其實會影響結果 |

原封不動留著、或一律被覆寫的資料，算「沒差」。只被搬到別處的資料，答「結果可能不同」也可以。陣列會問兩次：整個陣列，以及「項數不變、只有裡面的內容不同」（在紀錄裡是 `["staff", "[]"]`）。「有人在」和「有能力足夠的人在」只有第二次的答案不同。每個函式只問一題，之後新增的欄位只問新的那幾個。這一題只能指出**少了哪一項資料的規則**，不會告訴你規則是什麼。

**一次決定好幾件事的函式，每一件分開問。** 借書成功時，手上的本數會加一，所以「本數」一定會影響結果，就算合約忘了「最多 20 本」也一樣，`matters` 看不出來。所以多問兩題：

- `changes`：處理之後，哪些資料有可能變得跟原本不一樣？合約說某一項永遠不變，而你知道有例外，就會擋下。每個會改資料的函式問一次。
- `decides`：一次只看一件事，也就是回覆、處理後的某一項資料，或回傳結構的某個欄位：哪幾項輸入不同時，**這一件**會不同？這一件自己原本的值也算一項輸入。合約裡本數只影響帳面，提出需求的人卻說它會影響能不能借，就會擋下。

`decides` 只列出「會影響別的、但合約說不影響這一件」的輸入，因為其他的已經由 `matters` 問過；另外混入一樣多的、真的會影響的，免得每一列的答案都是「不會」。只有一件事會變、只有一項輸入，或合約允許好幾種正確的值時不問。有兩種情況答「會不同」一定可以：某一句只談這一件事的承諾，單獨讀起來提到這項輸入；或這項輸入被其他資料鎖死，根本沒辦法單獨變動。

在紀錄裡，`decides` 問的如果不是整個回覆，會多一個欄位寫明是哪一件，例如 `"output": ["o", "state"]`。

**單獨看都合理，合在一起不行。** 「3 號國家最多 700 元」如果沒人寫進 `requires`，每個國家看起來都可以，每個金額也都可以。`compared` 只問一次：想知道資料合不合理，哪些項目必須互相對照？Z3 會算出合約的答案：某一項的某個值，在一種情況下可以、在另一種情況下不行，這一項就要對照。兩邊的清單必須完全一樣。如果漏掉的條件只牽涉本來就要互相對照的那幾項，這一題看不出來，要靠其他題目。

**少一條規則、少一個例外，也問得到。** 回答「是」或「否」的函式會多兩種 `span` 題：

- **剛好過關的情境。** 工具挑出每條界線都剛好壓線、答案仍然是「是」的情境，例如剛滿 18 歲、剛好 500 元。知道「超過 300 元要滿 21 歲」的人，在這裡一定會給出和合約不同的範圍。每個是非項目的兩種值（對回答是或否的函式，還有每種代碼）都會和每條界線各配對一次：「第一次捐血只到 60 歲」要有一個第一次捐、而且剛好壓在年齡上限的人才看得出來。
- **最有利的情境。** 「其他條件都隨你挑，哪些國家有可能通過？」合約一律拒絕 3 號國家，而你知道小額可以，答案就會不同。只有合約真的一律拒絕某些值時才會問。

用代碼回答的函式也一樣，例如 `0 = 拒絕、1 = 人工審核、2 = 自動通過`。合約裡的 `result` 只和固定數字比較，而且最多六種結果時，就當成代碼。「是」換成其中一種結果：「其他都不變，年齡是多少時結果會是 2（自動通過）？」有幾種結果，就問其中的幾種減一：意思只要有任何不同，一定有兩種結果跟著不同，最多只有一種是沒問到的那種。回傳位置或金額的函式不是代碼，看下面的表格。沒有回傳值、只修改資料的函式目前沒有這種題目。

答案是最小值、最大值，加上中間的例外（最多四個）；代碼與是非則直接勾選。規則更複雜時可以回答「沒有這麼簡單」。檢查端會自己確認題目真的壓線，拿一個離界線很遠的情境來回答不算數。

漏掉的規則如果同時牽涉兩項資料，而且兩邊離合約現有的界線都很遠，這個方法可能看不出來。陣列有幾項也沒有範圍題：「超過 10 件要人工審核」如果沒人寫進合約，只有剛好出現 11 件的情境才會露餡。量測見 `PROGRESS_V03.md`。

**算出來的數字，用一張表問。** 「手續費 3%，但最多 500 元」少了後半句時，一般題目裡的金額都不夠大，看不出差別。所以會算數字的函式，每一項數字都要看過小、中、大，每個旗標和代碼都要看過每一種值，而且任兩項的每種組合至少出現一次。網頁把同一個函式的情境排成一張表，一列填一個結果。上限、最低收費、級距、滿額折扣都會讓某一列和合約不同。只對單一數字的特例（「剛好 777 元免費」）看不到，陣列也不適用。

會修改 struct 的函式，填一列很花時間，所以每一項數字只看小和大。

**不必知道電腦的數字上限。** 「沒有上限」的意思是「系統存得下就可以」。只有在結果真的塞不進 64 位元、而且沒有別的原因時，工具才接受這個說法。合約自己寫的上限，不論寫在 `requires` 還是 `ensures`，都會和「沒有上限」衝突。上限小於一千兆，或使用 32 位元型別時，也算衝突，因為那是大家應該知道的限制。

**回答是關於情境的事實，不是關於合約的意見。** 因此：

- 網頁不會透露合約現在怎麼寫，也不會說答對或答錯。問範圍的時候，被問的那一項不顯示數值，因為情境常常剛好壓在合約的界線上。其他題目仍可能用到同一個數值。
- 判定不受電腦快慢影響。求解器的上限算的是工作量，不是時間，所以你的電腦和 CI 會得到同樣的結果。時鐘只有兩處：每個問題有一個寬鬆十倍的時限，整次檢查有總時限（`--plugin-timeout-ms`）。超過時只會更嚴，不會放行。
- 合約改版後，舊的回答仍然有效。`zeta review ask --review 舊回答 --reviewer 小明` 只問還缺的部分，並混入幾題問過的，讓人猜不出改了哪裡。
- 回答只能新增，不能改寫。改變主意時會產生新的一份，並指名它取代哪一份。

### 會擋下的結果

| 規則 | 意思 |
|---|---|
| `REVIEW_DISAGREES` | 合約和某個回答不一致。訊息會列出那個情境 |
| `REVIEW_INCOMPLETE` | 還有近似的錯誤合約沒有被任何回答排除 |
| `REVIEW_UNSURE` | 有人回答「不確定」 |
| `REVIEW_UNDECIDED` | Z3 無法判定，或時間不夠。不算通過 |
| `REVIEW_NO_MEANING` | 合約裡有些句子在某些情況下沒有意義，例如讀到陣列外面，或求解器無法排除這種可能。`zeta audit` 會指出是哪一句 |
| `REVIEW_TOO_FEW` | 完整作答的人數不到 `--reviewers` |
| `REVIEWERS_DISAGREE` | 兩個人對同一題有不同答案。需求本身還沒講清楚 |
| `REVIEW_CONTRADICTION` | 同一個人給了兩種答案，也沒說哪個取代哪個 |
| `REVIEW_HISTORY_MISSING` | 某份回答建立在另一份之上，但那一份不見了 |
| `REVIEW_UNSIGNED`、`REVIEW_SIGNATURE_INVALID`、`REVIEW_UNKNOWN_KEY`、`REVIEW_KEY_SHARED` | 簽章的問題，見第 15 節 |
| `REVIEW_NOT_LOCKED`、`REVIEW_LOCK_MISMATCH` | 和鎖檔記錄的審計不同 |
| `REVIEW_INVALID` | 檔案格式不對 |

`REVIEW_OBSOLETE` 只是提示：有些回答談的是已經不存在的函式或欄位。

### 讓題目更好讀

`--words 檔案.zeta.words.json` 把名稱、單位和代碼換成日常用語，`--cases` 讓情境從黃金案例出發，數字比較自然。範例見 `examples/order_settlement.zeta.words.json`。`zeta review words my.zeta.spec` 產生一份空白的詞彙表，合約裡的每個名稱和代碼都列好了，只要填上日常用語；它不會覆蓋已經存在的檔案。還沒填的名稱，`review ask` 會列出來。詞彙表會影響人看到的意思，所以每份回答都記下詞彙表的雜湊；詞彙表本身要由懂業務的人看過。

### 兩份合約互相比對

讓兩個人（或兩個 AI）各自從同一份需求寫合約，互相不看：

```text
zeta review diff 甲.zeta.spec 乙.zeta.spec -o 分歧.html
```

只有 Z3 證明兩份意思相同才算通過。不同時，會列出每一個有分歧的情境，並產生一份只問這些情境的網頁。通常只要一到三題。兩份**剛好有同一個錯**時，這個方法看不出來。

### 從回答找出合約該怎麼改

```text
zeta review repair my.zeta.spec --review my.小明.zeta.review.json -o 提案.zeta.spec
```

它搜尋和每一個回答都一致的改法，每次提案都由 Z3 確認。有好幾種改法時，`--ask 追問.html --reviewer 小明` 會產生能分辨它們的題目。它不會覆寫原檔，也不會鎖檔。提案仍要重新審計。

少了整條規則時，沒有任何小改動符合回答，因為只有人知道規則是什麼。這時 `--ask` 產生的是另一種追問：針對對不上的那一項資料，問它在哪些值會通過、換了其他資料還成不成立。把新的回答一起交給 `repair`，它就能寫出「而且要滿 21 歲」這類條件，或在原條件旁邊加上例外。從表格的答案，它也能寫出上限和最低收費。級距從哪裡開始沒有人說過，所以寫不出來。

### 這個方法看不到什麼

- 工具沒有想到的錯誤類型。它不是從所有可能的合約裡挑，而是從「近似的錯誤」裡挑。量測結果見 `PROGRESS_V03.md`。
- 由 AI 照著合約代填的回答。請用簽章綁定真人，不要讓寫合約的 AI 作答。
- 使用者自己也不知道的需求。

## 15. 從審計員到執行檔的簽章鏈

沒有簽章時，能改檔案的人可以同時改合約、回答和鎖檔。簽章讓這件事需要別人的私鑰。

```text
zeta key new 小明.pem                       # 每個審計員、每個建置系統各一把
zeta review sign my.小明.zeta.review.json --reviewer 小明 --key 小明.pem   # 也可以直接在網頁裡簽
zeta build … --review my.小明.zeta.review.json --signers signers.json --receipt r.json --sign-key ci.pem
zeta receipt verify r.json --artifact out.rs --signers signers.json --signers-sha256 <指紋> --after 上次的收據.json
```

`signers.json` 說明誰算數：

```text
{
  "schema_version": "zeta-signers-v0.3",
  "min_reviewers": 2,
  "auditors": {"小明": ["<公鑰>"], "小蘭": ["<公鑰>"]},
  "builders": {"ci": ["<公鑰>"]}
}
```

- 審計員的鑰匙只能簽回答，建置系統的鑰匙只能簽收據，同一把不能兼任。
- `signers.json` 和私鑰一樣重要：能換掉它的人就能決定信任誰。把它的指紋存在倉庫以外，用 `--signers-sha256` 核對。
- 私鑰沒有密碼保護，不要放進版本控制。
- `zeta receipt verify` 從產物往回查：產物的雜湊、收據的簽章、合約、審計人數、每個審計員。

**退回舊版。** 把舊合約、舊回答和舊鎖檔一起放回去，簽章全部是真的。只有記得過去的人才看得出來。保留你上一次接受的收據，下次用 `--after` 帶入：當時簽過的回答只要少了一份就失敗。

| 規則 | 意思 |
|---|---|
| `RECEIPT_UNKNOWN_KEY`、`RECEIPT_SIGNATURE_INVALID` | 不是名單上的建置系統簽的，或內容被改過 |
| `RECEIPT_NOT_VERIFIED` | 收據沒有說 `VERIFIED` |
| `RECEIPT_FILE_MISMATCH` | 檔案不是收據所說的那一個 |
| `RECEIPT_NOT_REVIEWED` | 沒有審計、人數不足，或審計的是另一份合約 |
| `RECEIPT_ROLLBACK` | 上次收據裡的回答不見了，可能是退回舊合約 |
| `SIGNING_KEY_REFUSED` | 這把鑰匙不在 `signers.json` 的建置系統名單裡，建置不會簽收據 |

需要套件 `cryptography`：`pip install "verifyier-zeta[sign]"`。沒有安裝時，所有簽章都算無效。

## 16. 不只信任一個元件

| 插件 | 用在 | 如果這個元件錯了，它會發現 |
|---|---|---|
| `cross-check` | `verify`、`build` | **Z3**。每一項證明都由另一個求解器 cvc5 在另一個行程重新證明 |
| `translation-check` | `build` | **程式碼產生器、`rustc`、Python**，還有**驗證器自己**。拿幾百組輸入實跑產物，與獨立的參考直譯器逐一比對 |

- cvc5 找到反例是 `SOLVERS_DISAGREE`，沒有答案是 `CROSS_CHECK_UNDECIDED`，沒有安裝或當機是 `CROSS_CHECK_UNAVAILABLE`，`requires` 沒有任何合法輸入是 `CROSS_CHECK_VACUOUS`。需要套件 `cvc5`：`pip install "verifyier-zeta[cvc5]"`。
- 產物的結果不同是 `TRANSLATION_MISMATCH`。守衛改變了結果是 `GUARD_CHANGES_RESULT`，守衛放行了不合法的輸入是 `GUARD_ACCEPTS_VIOLATION`。實跑時違反了「已證明」的規則是 `PROOF_CONTRADICTED`。
- 產物跑不起來是 `TRANSLATION_NOT_RUN`，某個函式找不到任何能跑的輸入是 `TRANSLATION_NOT_TESTED`。沒走到的分支只會提醒：`BRANCH_NOT_TESTED`。
- 兩者都可能要幾十秒，所以有自己的時間上限（預設 10 分鐘），可用 `--plugin-timeout-ms` 調整。

`zeta smt2 export 檔案.zeta -o 資料夾` 把每一項證明寫成標準的 SMT-LIB2 檔。任何求解器都應該對每個檔案回答 `unsat`。

**仍要信任的東西。** 兩個求解器收到的問題來自同一個符號執行器。`translation-check` 用不同的程式補這一塊，但它是測試，不是證明。

## 17. 證明換速度：`proved-rust`

一般產生的 Rust 每次讀陣列、每次加減都檢查一次。這些檢查已經被證明用不到。

```text
zeta build … --target rust --plugin proved-rust
```

原本的程式一個位元組都不變，後面多出 `pub unsafe fn proved_<函式名>`：

- 陣列存取與固定位元運算不再檢查。
- `int` 的運算要由兩個求解器都證明塞得進 64 位元，才拿掉檢查；證不出來就保留。
- 傳值的陣列與 struct 改用借用，不再整包複製。

呼叫的人違反 `requires` 就是未定義行為，所以它是 `unsafe`。安全的入口是 `checked_<函式名>`，它會先檢查 `requires` 再呼叫快速版。這個插件一定會帶上 `cross-check`、`boundary-guard` 與 `translation-check`，少一個都不會建置。只支援 Rust（`PROVED_RUST_ONLY`），名稱已被使用時是 `PROVED_NAME_COLLISION`。

老實說：大部分的加速來自不再複製陣列。拿掉檢查本身，依函式不同，可能快將近一倍，也可能完全沒差。數字見 `PROGRESS_V03.md`。

## 18. `enum` 與 `match`

```zeta
enum Order { Draft, Paid, Shipped, Cancelled }

spec fn may_move(from: Order, to: Order) -> bool {
    match from {
        Order::Draft => to == Order::Paid || to == Order::Cancelled,
        Order::Paid => to == Order::Shipped || to == Order::Cancelled,
        _ => false,
    }
}

fn step(mut state: Order, to: Order) -> bool
    ensures {
        result == may_move(old(state), to);
        state == if result { to } else { old(state) };
    }
{
    let allowed: bool = match state {
        Order::Draft => to == Order::Paid || to == Order::Cancelled,
        Order::Paid => to == Order::Shipped || to == Order::Cancelled,
        _ => false,
    };
    if allowed { state = to; }
    return allowed;
}
```

- `match` 是運算式，每個分支給一個值。每種情況都要寫到，或用 `_ =>` 當最後一個分支。漏寫、重複、或 `_` 之後還有分支，都是型別錯誤。
- 值只能用 `==` 和 `!=` 比較，不能比大小，也不能用 `as` 轉成數字。
- 合約可以說「不管是哪一種」：`forall |s: Order| …`。

```zeta-reject
enum Light { Red, Green }
fn next(l: Light) -> Light ensures { result != l; } { return l; }
```

## 19. `Map<K, V>`

| 寫法 | 意思 |
|---|---|
| `Map { }`、`Map { 1: 10, 2: 20 }` | 字面值。同一個鍵寫兩次時，後面的算數 |
| `has_key(m, k)` | `k` 在不在裡面 |
| `m[k]` | `k` 的值。要先證明它在裡面（`map_key_present`） |
| `get_or(m, k, d)` | `k` 的值，不在裡面就是 `d` |
| `m[k] = v;` | 放進去或蓋掉。`m` 必須可變 |
| `remove(m, k)` | 拿掉 `k` 之後的 `m`。`k` 不在裡面時就是原來的 `m` |
| `a == b` | 鍵相同，每個鍵的值也相同。放進去的順序沒有影響 |

`remove` 回傳新的對應，不會改到 `m`。要改 `m` 就寫 `m = remove(m, k);`，產生的程式會直接刪除，不會複製。

```zeta
struct Seat { guest: u32, paid: bool }

fn cancel(mut seats: Map<u32, Seat>, seat: u32, guest: u32) -> bool
    ensures {
        result == (has_key(old(seats), seat) && old(seats)[seat].guest == guest && !old(seats)[seat].paid);
        seats == if result { remove(old(seats), seat) } else { old(seats) };
    }
{
    if !has_key(seats, seat) { return false; }
    let found: Seat = seats[seat];
    if found.guest != guest || found.paid { return false; }
    seats = remove(seats, seat);
    return true;
}
```

「其他的鍵都沒有變」也可以用 `forall` 說。量詞的型別用鍵的型別：

```zeta
fn credit(mut balance: Map<u64, i64>, who: u64, amount: i64)
    requires { 0 <= amount; amount <= 1_000_000; get_or(balance, who, 0) <= 1_000_000_000; }
    ensures {
        has_key(balance, who);
        balance[who] == get_or(old(balance), who, 0) + amount;
        forall |k: u64| k != who ==> has_key(balance, k) == has_key(old(balance), k);
        forall |k: u64| k != who && has_key(balance, k) ==> balance[k] == old(balance)[k];
    }
{
    balance[who] = get_or(balance, who, 0) + amount;
}
```

```zeta-reject
fn read(m: Map<u32, i64>, k: u32) -> i64 ensures { result == get_or(m, k, 0); } { return m[k]; }
```

沒有辦法走過每一個鍵，也沒有「有幾個鍵」。合約裡的鍵是數學整數：超出鍵型別的數字不在任何對應裡，`has_key(m, 0 - 1)` 對 `Map<u32, …>` 是 `false`。

## 20. 遞迴

```zeta
fn gcd(a: u64, b: u64) -> u64
    ensures { b == 0 ==> result == a; a == 0 && b != 0 ==> result == b; a != 0 || b != 0 ==> result > 0; }
    decreases { b }
{
    if b == 0 { return a; }
    return gcd(b, a % b);
}
```

`decreases` 寫在 `ensures` 後面。每次遞迴呼叫時，被呼叫者的 `decreases` 不可為負，而且要比呼叫者一開始的值小（`fn_decreases_nonneg`、`fn_decreases_strict`）。互相呼叫的每個函式都要寫。沒寫的遞迴是 `UNSUPPORTED_RECURSION`。

```zeta-reject
fn forever(n: u32) -> u32 ensures { result == 0; } decreases { n } { return forever(n); }
```

證明保證會結束，不保證堆疊夠深。產生的程式真的會一層一層呼叫，很深的遞迴要改寫成迴圈。

### 遞迴的 `spec fn`：合約裡的「總和」

「全部加起來」這種話，要用會呼叫自己的 `spec fn` 才說得清楚。它同樣要寫 `decreases`：

```zeta
spec fn sum_of(a: Array<u32>, count: int) -> int
    requires { 0 <= count; count <= len(a); }
    decreases { count }
{
    if count == 0 { 0 } else { sum_of(a, count - 1) + a[count - 1] }
}

fn total(a: Array<u32>, n: i64) -> i64
    requires { n == len(a); n <= 1_000_000; }
    ensures { result == sum_of(a, n); }
{
    let mut i: i64 = 0;
    let mut sum: i64 = 0;
    while i < n
        invariant { 0 <= i && i <= n; }
        invariant { 0 <= sum && sum <= i * 4_294_967_295; }
        invariant { sum == sum_of(a, i); }
        decreases { n - i }
    {
        sum = sum + (a[i] as i64);
        i = i + 1;
    }
    return sum;
}
```

- 每次呼叫自己時，`decreases` 要變小而且不是負數，`requires` 也要成立。迴圈不變量照著同一個方向寫（上例都是從左邊加起），證明就只需要展開一步。
- 就算定義寫錯，它也不會自相矛盾而讓別的東西「被證明」：沒有變小的那次呼叫，值當作未知，而且這個 `spec fn` 自己不會通過。
- 回傳值只能是數字、`bool` 或 `enum`。陣列與 `Map` 參數（或含有它們的 struct）必須原封不動往下傳。不能寫 `ensures`，不能和別的 `spec fn` 繞成一圈。
- 參數型別是 `u32` 這類時，呼叫的人要證明數字放得下。陣列裡面的數字沒有這項保證，需要就寫進 `requires`。
- 「每個數都不是負的，所以總和不是負的」需要歸納法，求解器不會自己想到。把它寫成另一條 `ensures`，程式可以靠迴圈不變量證明；但人工審計會找不到問題來檢查這一條，`zeta review ask` 會說審計無法完整。已經有 `result == sum_of(…)` 時就不要再寫。
- 用在 `requires` 時，`checked_` 函式在執行期最多呼叫 250 層，超過就拒絕這筆輸入。

```zeta-reject
spec fn endless(n: int) -> int decreases { n } { endless(n) + 1 }
fn f(n: int) -> int ensures { result == endless(n); } { return n; }
```

## 21. 第二套證明：`wp-cross-check`

`cross-check` 換掉的是求解器，問題還是同一套程式算出來的。`--plugin wp-cross-check` 連問題都重新算：`wp.py` 從 `return` 往回推（反向最弱前置條件），不使用 `verifier.py` 的任何程式，再交給 cvc5 證明。

- 找到反例是 `WP_FRONTENDS_DISAGREE`，沒有答案或無法表達是 `WP_CROSS_CHECK_UNDECIDED`，`requires` 沒有合法輸入是 `WP_VACUOUS`，cvc5 沒安裝或當機是 `WP_CROSS_CHECK_UNAVAILABLE`。
- cvc5 也為每一項寫出 Alethe 格式的證明。`--proof-checker carcara` 會把每一份證明交給獨立的檢查程式 [Carcara](https://github.com/ufmg-smite/carcara)。它不接受是 `PROOF_REJECTED`，沒有證明是 `PROOF_MISSING`，它跑不起來是 `PROOF_CHECKER_UNAVAILABLE`，三種都不通過。
- 沒有指定檢查程式時，`PROOF_MISSING` 只是提醒。

報告與收據寫的就是發生過的事：

| 欄位 | 意思 |
|---|---|
| `proofs`、`confirmed` | 要證明幾項、cvc5 同意幾項 |
| `alethe_proof_checked` | 幾項有完整的證明。cvc5 在轉成 Alethe 之前自己檢查過，這裡**沒有別人**看過 |
| `third_party_check` | `"status": "not requested"`，或 `"done"` 加上檢查程式的名稱、版本、雜湊，以及 `accepted`、`rejected`、`no_proof` 各幾項 |

## 22. 其他建置目標

| 選項 | 產物 |
|---|---|
| `--target rust-crate -o 資料夾` | `Cargo.toml` 與 `src/lib.rs`，可以直接當成相依套件 |
| `--target wasm -o 檔案.rs` | Rust 原始碼，每個只用數字、`bool`、`enum` 的函式多一個 `zeta_export_<函式名>`。加上 `--compile-check` 會用 `rustc` 編成旁邊的 `.wasm` |
| `--nostd` | 以上三種 Rust 產物都不使用 `std`。需要陣列或對應時使用 `alloc` |

- 收據、簽章、`proved-rust`、`boundary-guard`、`translation-check` 都可以一起用。檔案全部寫好才算成功，任何一步失敗就一個都不寫。
- 有 `boundary-guard` 時，匯出的是會先檢查 `requires` 的版本，不合法的呼叫會中止（trap）。沒有的話，檔案開頭會註明它不檢查。
- `translation-check` 會在 Node.js 裡實際執行編好的 `.wasm`，與直譯器比對。
- 找不到編譯目標是 `WASM_TARGET_MISSING`（`rustup target add wasm32-unknown-unknown`），編譯失敗是 `WASM_COMPILE_FAILED`，名稱相撞是 `WASM_EXPORT_NAME_COLLISION`。

## 23. 加密的私鑰與撤銷

- `zeta key new`、`zeta key show`、`zeta review sign` 的 `--passphrase-env 變數名` 從環境變數讀密碼，私鑰檔會用它加密。建置時用 `--sign-key-passphrase-env`。
- 私鑰外流時，把公鑰加進 `signers.json` 的 `"revoked"` 清單。之後它簽過的審查紀錄是 `REVIEW_KEY_REVOKED`，收據是 `RECEIPT_KEY_REVOKED`。一個人用過好幾把鑰匙時，收據會列出每一把，撤銷任何一把都算。
- v0.4 以前的收據只記下一把。同一個人有好幾份審查紀錄時無法確定是哪幾把，所以是 `RECEIPT_KEYS_UNKNOWN`，要用 `--review` 附上原始紀錄才能確認。

## 24. 讓代理自己補不變量

`zeta run-agent --auto-suggest` 在迴圈證明失敗時自動執行 `zeta suggest`，把找到的不變量、終止量度或具體反例寫進給代理的回饋檔。它只是提示，程式仍要自己通過驗證。
