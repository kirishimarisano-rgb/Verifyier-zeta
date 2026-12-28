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

- 識別字只能用 ASCII。`old`、`len`、`result` 是保留名稱。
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
- 不支援遞迴的 `fn`、`spec fn` 或 `struct`。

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

只跑 `zeta audit` 時，擋不住「有寫但寫錯」的業務規則，也不會逐一檢查 struct 的每個欄位是否都有約束。第 13 節的三個合約插件會補上這兩塊：漏鎖的欄位、不唯一的答案，以及和人工案例不符的條件。業務規則本身對不對，仍然要靠人確認。

## 10. `zeta verify` 的失敗規則

| 規則 | 要證明什麼 |
|---|---|
| `postcondition`、`assert` | 條件在每條路徑上都成立 |
| `call_precondition` | 呼叫時滿足對方的 `requires` |
| `int_overflow` | 固定位元運算與 `as` 轉型不超出範圍，包含中間結果與無號減法 |
| `array_bounds`、`div_by_zero` | 索引在範圍內、除數不為零 |
| `loop_invariant_entry`、`loop_invariant_preserve` | 不變量在進入前成立，且每一輪都保持 |
| `loop_decreases_missing`、`…_nonneg`、`…_strict` | 迴圈會結束 |
| `spec_domain` | 合約、`invariant` 或 `decreases` 沒有越界 |
| `contradictory_precondition` | `requires` 有合法輸入 |

每個失敗都附行號，能找到反例時也會附上具體數值。`unknown` 與逾時都算失敗。

## 11. 大小限制

運算式巢狀 128 層、區塊巢狀 64 層、`else if` 256 段；超過會得到明確的語法錯誤。單一函式的執行路徑超過 64 條後會自動合併，結果不變，但反例可能較少細節。陣列的 `==` 是保守比較：證明相等時一定相等，但逐元素相同的兩個陣列不一定能直接證出 `==`，此時改用長度加 `forall`。

## 12. 呼叫產生的程式

| | Python | Rust |
|---|---|---|
| `int` | 任意精度 | 檢查式 `i64`，超出範圍會中止；過大的常數可能無法編譯 |
| 固定位元整數 | `int`，不在執行期檢查 | 對應型別 |
| `Array<T>` | `list` | `Vec<T>` |
| `mut` 純量 | 傳 `_zeta_ref(值)`，再讀 `.value` | `&mut` |
| `mut` 陣列／struct | 直接傳物件，會就地修改 | `&mut` |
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
| `--external-plugin 指令` | `audit`、`lock`、`verify`、`build` | 執行外部檢查程式，可重複 |
| `--plugin-timeout-ms 毫秒` | 同上 | 每個插件各自的總時間，預設等於 `--timeout-ms` |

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
