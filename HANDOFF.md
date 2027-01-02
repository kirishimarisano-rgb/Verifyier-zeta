# Verifyier-zeta Handoff (v0.1 — 4-Hour Full Autonomous Delivery)

## 1. Completed Scope (Hours 1–4)
- **Hour 1 — Core Frontend, Anticheat, Z3 Verifier, Auditor & CLI**:
  - `src/zeta/lexer.py`, `ast_nodes.py`, `parser.py`, `typecheck.py`: Full Zeta frontend supporting `int`, `i64`, `u64`, `i32`, `u32`, `bool`, `Array<T>`, `struct`, `spec fn`, `fn`, `requires`, `ensures`, `old(...)`, `invariant`, `decreases`, `assert`, `forall`, `exists`, `==>`, `let`, `let mut`, `if/else`, `while`, `return`, and `as` casts. Enforces ASCII-only identifiers, purity of `spec fn`/contracts, acyclic `spec fn`/structs, no parameter shadowing, and no duplicate `mut` argument aliasing.
  - `src/zeta/anticheat.py`: AST-level forbidden-construct guard (`assume`, `unsafe`, `sorry`, `admit`, `extern`, `panic`), canonical span-stripped contract AST SHA-256 fingerprinting (`zeta-lock-v0.1`), tamper-evident lock validation, and `monitor` verifying exact `spec <-> lock <-> impl` equivalence (blocking body-less helper `fn` axiom injection).
  - `src/zeta/verifier.py`: Forward symbolic executor + deterministic 3-stage Z3 solver (Stage 0 sound EUF `mod` abstraction for quantified modulo congruence, Stage 1 quantifier-free array bounds fast-path, Stage 2 full Z3 fallback with full element bounds). Checks div/mod by zero + signed `MIN / -1` / `MIN % -1`, array read/write bounds, fixed-width overflow (`+`, `-`, `*`, unary `-`, narrowing `as`), loop invariant entry/preservation, mandatory `decreases` non-negativity + strict decrease, callee preconditions, `assert`, and `ensures`. Produces concrete Z3 counterexamples + rule name + line/col; blocks unmeasured recursion and body-less `fn`; never treats `unknown` as PASS.
  - `src/zeta/auditor.py`: Checks `requires` satisfiability, `ensures` feasibility, generates 2 visibly distinct valid & 2 invalid concrete inputs, and tests lazy implementations (`0`, `1`, `-1`, `false`, `true`, `[]`, zero-struct, no-op struct, unchanged param) to reject weak contracts.
  - `src/zeta/cli.py`: `zeta audit`, `zeta lock`, `zeta verify`, `zeta monitor`, plus Hour 3's `zeta build` and `zeta run-agent` (all supporting `--json`, exit `0` = PASS, `1` = FAIL).
- **Hour 2 — Semantic Hardening & Real-World Business Examples**:
  - Verified per-state lexical block scoping, nested `if`/`while` havocing, nested struct/array mutation (`rb.buf[rb.tail] = val`), modular `void` + `mut` callee updates, `mut`-aliasing rejection, and `forall`/`exists` quantifiers.
  - 4 complete examples (each with `.zeta.spec`, `.zeta.lock.json`, `.zeta`): `bank_transfer`, `binary_search`, `rbac_state_machine`, and `ring_buffer`.
- **Hour 3 — Verified-Only Build (`python` | `rust`) & Circuit-Breaker Agent CLI**:
  - `src/zeta/codegen.py`: Emits Python 3.12 (with keyword escaping and exact integer `_zeta_tdiv`/`_zeta_trem`) or Rust 2021 (with strict keyword escaping and `rem_euclid` for mathematical `int` `%`) ONLY after `monitor` AND `verify` both pass (zero bypass flags). Verified end-to-end by compiling and running native Rust binaries with local `rustc 1.98.1`.
  - `src/zeta/agent.py`: Model-agnostic subprocess dispatch (`zeta run-agent`) with structured JSON/Markdown feedback and 6 circuit breakers (`CHEAT_ATTEMPT_TRIP`, `REPEATED_FAILURE_SIGNATURE`, `OSCILLATION_DETECTED`, `NO_PROGRESS_DIFF`, `MAX_ITERS_EXCEEDED`, `AGENT_TIMEOUT`/`AGENT_NONZERO_EXIT`).
- **Hour 4 — Adversarial Red-Team Suite & Documentation**:
  - `tests/test_hour4_redteam.py` (16 adversarial tests covering Unicode homoglyphs, zero-width spaces, parameter type widening, struct field reordering, simultaneous spec+impl swap, partial lockfile tampering, `i64::MIN` arithmetic/rem/cast boundaries, negative `decreases`, un-invarianted struct mutation in loops, mutual recursion axiom bypass, `spec fn` `ensures` injection, 3-way cyclic contradictions, no-op transfer smuggling, and oscillation circuit breaker).
  - Documentation & prompts: `README.md`, `AGENTS.md`, `prompts/spec_author.md`, `prompts/impl_agent.md`, `prompts/security_auditor.md`, and `HANDOFF.md`.

## 2. Commands Executed & Observed Results
- `pytest -v tests` → **74 passed in 8.20s** (0 failed, 0 skipped) across:
  - `tests/test_examples_and_cli.py` (4 tests)
  - `tests/test_verifier_bugs.py` (20 tests)
  - `tests/test_anticheat_and_audit.py` (22 tests)
  - `tests/test_hour2_semantics_and_examples.py` (8 tests)
  - `tests/test_hour3_build_and_agent.py` (6 tests, including real `rustc 1.98.1` compilation & native binary execution of all 4 examples)
  - `tests/test_hour4_redteam.py` (16 tests)
- Direct CLI checks on all 4 examples (`bank_transfer`, `binary_search`, `rbac_state_machine`, `ring_buffer`):
  - `zeta audit <spec> --json` → `PASS` (exit 0; 2 valid + 2 invalid samples, 0 smuggled lazy candidates)
  - `zeta lock <spec>` → `PASS` (exit 0; deterministic `.zeta.lock.json`)
  - `zeta monitor --spec ... --lock ... --impl ...` → `PASS` (exit 0; exact SHA-256 match)
  - `zeta verify <impl> --json` → `PASS` (exit 0; 0 failures)
  - `zeta build --target rust --compile-check` & `--target python --compile-check` → `PASS` (exit 0; native Rust executable & Python modules executed with all runtime assertions passing)

## 3. Known Limitations & Priority Risks for GPT-6.3 Astra Audit
1. **Rust lowering of mathematical `int` -> `i64` (`src/zeta/codegen.py`)**: Zeta's unbounded `int` has no overflow check in Z3 and compiles to arbitrary-precision `int` in Python, but lowers to `i64` in Rust. Programs targeting Rust that require overflow-freedom guarantees should use fixed-width `i64`/`u64`/`i32`/`u32` (or add explicit bounds in `requires`).
2. **`spec fn` preconditions and division in specs (`src/zeta/verifier.py`)**: `spec fn` bodies are inlined directly in `eval_spec_expr`; `spec fn` `requires` clauses are typechecked, and division/modulo inside specification expressions (`requires`/`ensures`/`spec fn`) is not separately checked for `rhs != 0` well-definedness (division by zero IS strictly checked in all executable code).
3. **Quantified Stage 0 EUF `mod` abstraction (`_abstract_mod_expr`)**: Sound for `UNSAT` (theory weakening) and skips nested quantifiers to avoid de Bruijn index subtleties; Astra should inspect `_abstract_mod_expr` carefully for any edge case in `z3.substitute_vars` variable ordering.
4. **No recursive `fn` termination proofs yet**: Direct and mutual `fn` recursion is explicitly rejected (`UNSUPPORTED_RECURSION`) in v0.1 to prevent axiom unsoundness (`fn boom() ensures { false } { return boom(); }`).
5. **Symbolic path explosion bound**: `verifier.py` uses path-splitting symbolic execution on `if/else` (clean counterexamples, fast on real examples); deeply chained sequential `if`s (e.g., 20+ independent branches in one function) would benefit from automatic `z3.If` state merging in v0.2.
6. **Auditor trivial-candidate coverage (`src/zeta/auditor.py`)**: Tests a concrete catalog of lazy implementations (`0`, `1`, `-1`, `false`, `true`, `[]`, zero-struct, no-op struct, unchanged param); adversarial contracts specifically excluding those constants (e.g. `ensures { result >= 2 }`) could still pass `audit` unless complemented by randomized/property-based candidate synthesis in v0.2.
7. **Trusted `--agent-cmd` operator input (`src/zeta/agent.py`)**: Uses `subprocess.run(argv, shell=False)` (preventing shell metacharacter injection via paths), but the `--agent-cmd` template itself is assumed operator-trusted.

## Audit Round 1 (GPT-6.3 Astra)

本輪從 `feat/neon-4h` 的 `b13fe96` 建立 `audit/astra-r1`。以下結論更新前文的整數與規格限制。

### 語意與驗證

- Zeta 的 mut 一律寫回呼叫端。只有獨立呼叫或完整的宣告初值、賦值右側、回傳值可含直接的可變呼叫。型別檢查會拒絕條件、短路、索引、轉型和其他巢狀位置，因此迴圈只需追蹤合法的直接呼叫。禁止遮蔽可變區域變數，並限制 old 只能讀取入口參數與量詞綁定。
- Python 使用 _zeta_ref，Rust 使用可變借用。外部 Python 呼叫者用 `_zeta_ref(value)` 傳入可變純量，從 .value 取回結果。為相容現有範例，若聚合參數與回傳型別相同，外部仍可直接傳入值。要觀察寫回時請傳 Python 參照或 Rust &mut。已修正複合值別名、區塊遮蔽、巢狀陣列寫入、保留字轉譯與來源檔名逸出問題。
- 規格、執行驗證和兩個後端的除法向零截斷，餘數與被除數同號或為零。除數必須非零，固定位元有號整數仍排除最小值除以或取餘於 -1。Rust 的數學 int 使用檢查式 i64 運算及轉型，超出範圍會中止，過大常數可能編譯失敗。Z3 和 Python 仍使用任意精度，證明不保證 Rust 的數學整數永遠可表示。
- 驗證器在原有條件和量詞範圍內檢查規格除數與 spec fn 呼叫前置條件，也驗證規格函式本身。Stage 0 保留反序 de Bruijn 替換，改用新鮮常數避免捕獲，略過 Lambda 與巢狀量詞。內部符號和使用者名稱分開。
- 監控拒絕重複 JSON 鍵。建置與代理共用已監控的實作 AST。代理執行後若規格或鎖檔改變，流程中止。起始鎖檔仍須由可信來源提供。
- 稽核器對後置條件可行性與候選實作檢查的未決結果採失敗處理。若可行性查詢未決，另以單元素陣列限制搜尋見證，保留完整原條件，僅接受明確的 SAT。這仍是存在性檢查，無法保證每個輸入都有解。

### 回歸結果

- `tests/test_astra_audit_r1.py` 在起始版本的獨立副本得到 `51 failed in 18.34s`。修補後執行 `python -m pytest -v --basetemp=.venv/t4 --tb=short` 得到 `125 passed in 37.45s`，含原有 74 項。沒有跳過或修改原有測試與範例契約。
- 使用 Python 3.12.10 和 rustc 1.98.1。執行測試會先驗證後置條件，再執行產出的 Python 與 Rust 2021 最佳化程式。另連續執行 10 次環形緩衝區契約稽核，全部通過。
- Windows 沙箱拒絕讀取 pytest 私有暫存目錄。本機測試透過未納入版本控制的虛擬環境設定讓暫存目錄繼承工作區權限。

## Audit Round 2 (Claude Opus)

本輪從 `audit/astra-r1` 的 `902a826` 建立 `audit/opus-r2`。以下結論更新前文「Known Limitations」第 2、5、6、7 項與第一輪的稽核說明。語言規則的完整說明移到 `docs/zeta-lang.md`，頁內程式碼會被測試執行。

### 指定修補

- **Rust 名稱遮蔽**：產物一律用 `::std::…` 絕對路徑、`::std::primitive::…` 與 `self::函式`。使用者可以宣告名為 `Vec`、`std`、`core`、`usize`、`Clone`、`TryFrom`、`BorrowMut`、`Option` 的 struct，或名為 `drop`、`Some`、`None` 的函式。名為 `None`、`Some`、`Ok`、`Err` 的變數會改名，因為 Rust 會把它們當成樣式。Python 只有一個命名空間，函式名優先，其次 struct，變數讓位。
- **代理指令插值**：先把樣板切成引數，再逐一填入占位符，值不會再被解析。未知占位符、未閉合引號、空指令在開始前就以 `AGENT_CMD_INVALID` 結束。Windows 的 `.cmd`／`.bat` 會由 `cmd.exe` 重新解讀命令列，因此拒絕含 `& | < > ^ % ! "` 或換行的路徑。
- **規格定義域**：合約、不變量、`decreases` 與 `spec fn` 內的索引都檢查界限，窄化轉型檢查範圍。`==>`、`&&`、`||`、`if` 與量詞的守衛有效，前面的子句也能保護後面的子句，反向不行。
- **稽核**：新增 `CONTRADICTORY_SPEC_FN_PRECONDITION`、`SPEC_DOMAIN` 涵蓋索引與轉型，以及 `exists c. forall 合法輸入. ensures(c)` 的常數搜尋。無法判定時以 `CONSTANT_SOLVER_UNKNOWN` 判失敗。沒有參數的函式或 `mut` 後態若被合約限定成唯一值，只回報 `CONSTANT_CONTRACT` 提示。

### 紅隊另外找到並修補

| 範圍 | 問題 |
|---|---|
| 詞法 | 非 ASCII 數字（孟加拉數字 `৪` 看起來像 8，實際是 4）；註解內的雙向控制字元；單獨的 CR 可把 `ensures` 藏進註解；BOM 與超長字面值造成崩潰 |
| 語法 | 深層巢狀造成 `RecursionError`；`a == b == c` 被默默解讀成 `(a == b) == c` |
| 型別 | 重複或名為 `result` 的量詞變數；把沒有回傳值的呼叫當值使用 |
| 驗證器 | 空檔案、互相矛盾的 `requires` 判為 PASS；欄位名 `ctx`、`ast` 與空 struct 造成崩潰；連續 `if` 造成路徑爆炸 |
| 產生器 | 無號負號、條件內的 struct 字面值、大型 `u64` 轉型、`i64::MIN`、不可達分支內的常數溢位讓 `rustc` 失敗；Python 呼叫端把同一物件同時傳給 `mut` 與傳值參數時結果錯誤 |
| 建置 | `-o` 可覆寫 spec、lock 或實作；編譯檢查失敗仍留下檔案；輸出檔名含空白或中文時 `rustc` 檢查失敗 |
| 代理 | 監控讀檔前一刻換掉整份合約可通過；孫行程佔住輸出管線時逾時機制失效；啟動失敗與無法解碼的輸出未轉成斷路原因；Windows 找不到 `.cmd` 入口 |
| CLI | 未預期例外沒有 JSON；舊式主控台編碼造成崩潰；逾時可設為 0 或負數 |

路徑超過 `MAX_LIVE_PATHS`（64）後合併成單一符號狀態。各路徑條件互斥，因此合併不增減可達狀態。20 個連續 `if` 由無法完成降到 1 秒內，錯誤命題仍有反例。

常數搜尋用反例逐步收斂。帶範圍的陣列（例如 `Array<i64>`）容易讓 Z3 回 `unknown`，所以另以固定小長度、元素保留符號的輸入找反例，只採用可轉移的方向：小輸入上的 SAT 可作為反例，小輸入上的 UNSAT 可證明沒有常數。

### 新增內容

- `examples/order_settlement`：訂單狀態機、部分退款、佣金分帳守恆、待結算佇列。
- `docs/zeta-lang.md`；`prompts/spec_author.md` 改為訪談填空表；`prompts/impl_agent.md` 加入檔案權限與防越獄規則；`AGENTS.md` 加入防竄改與提示注入規則。
- `tests/test_opus_audit_r2.py`：262 項。Rust 名稱案例合併成一個最佳化執行檔，每個案例一個模組。

### 實測結果

環境：Windows 11、Python 3.12.10、rustc 1.98.1。既有 125 項測試與 4 個範例合約未修改。

- `python -m pytest -v --basetemp=.venv/r2/whole --tb=short -p no:cacheprovider` → **387 passed in 52.15s**，零失敗、零跳過。包含既有 125 項、新增 262 項，以及 55 項實際執行 `rustc` 產物的測試。
- 修補前對照（`902a826` 的獨立副本）：新測試中可在舊介面執行的 161 項，**98 failed、63 passed**。通過的是刻意保留的正向對照。未列入的是舊版沒有的函式、原生執行，以及兩項會因路徑爆炸而跑不完的測試。名稱案例的 Rust 產物在舊版 21 個只有 13 個能編譯，新版 21 個全部可編譯。
- 差分模糊測試：843 個隨機程式，名稱從衝突清單抽取。其中 345 個安全程式，驗證器證明的結果與獨立直譯器、實際執行的 Python 和最佳化編譯的 Rust 完全相同，差一的結果全部被拒絕；另外 498 個執行時會出錯的程式全部被驗證器拒絕。其中 651 個強制每次都合併路徑。
- 迴圈健全性模糊測試：148 個隨機迴圈程式、740 個以實際執行推翻的命題，沒有任何一個被驗證通過。
- 稽核穩定性：28 個合約在 8 個行程以隨機順序稽核 463 次，判定全部正確，沒有 `unknown`。
- `order_settlement` 突變測試：14 個業務錯誤全部被驗證器擋下，其中 10 個收進測試。
- WSL Ubuntu（Python 3.14.4，Z3 以替身取代）：12 種含引號、空白、換行、大括號與 shell 字元的路徑，經真實子行程回傳後逐字相同。

模糊測試腳本未納入版本控制。

Windows 防毒軟體可能把剛編譯的執行檔關進沙箱，使原生測試逾時或卡住。本輪途中 Norton 就曾扣住所有新執行檔；把 repo 資料夾加入例外清單後恢復正常。遇到這種情況要排除環境問題後重跑，不可跳過測試。

### 已知限制

1. Rust 的 `int` 仍是檢查式 `i64`，超出範圍會中止，過大的常數可能無法編譯。
2. 產生的程式不檢查 `requires`，外部呼叫端要自行保證。Python 呼叫端若傳入兩列共用同一個 `list` 的巢狀陣列，行為不在保證內。
3. 回傳型別與 `mut` 聚合參數相同時，Python 外部呼叫直接傳物件只會改到副本（第一輪為相容既有測試保留）。要觀察寫回請傳 `_zeta_ref`。
4. 稽核能發現「常數或照抄就能通過」的合約，不能發現漏了某個欄位的約束，也不能判斷業務規則是否寫對。
5. 陣列 `==` 健全但不完備：逐元素相同不一定能直接證出 `==`。
6. 起始的 spec 與 lock 必須來自可信來源。代理流程會偵測執行期間的改動，但無法判斷一開始拿到的合約是否正確。
7. 樣板若自行啟動 shell，並把占位符放進 shell 腳本文字，路徑仍會被那個 shell 解讀。寫法見 `README.md`。
8. 遞迴 `fn` 仍不支援。

## v0.2 Plugins & Contract Hardening (Claude Opus)

本輪從 `feat/neon-4h` 的 `e7c7e04`（第二輪合併後）建立 `feat/v0.2-plugins`。既有 387 項測試與 5 個範例的 `.zeta.spec`／`.zeta.lock.json`／`.zeta` 都沒有修改。使用方式見 `docs/zeta-lang.md` 第 13 節，規則見 `AGENTS.md` 的「Plugin Constitution」。

### 結構

| 檔案 | 內容 |
|---|---|
| `registry.py` | 內建插件清單與兩個例外類別。沒有啟用插件時只載入這一個檔 |
| `plugins.py` | 插件總線：設定、時間預算、判定彙整、輸入檔監看、外部子行程 |
| `contract_checks.py`、`cases.py` | `frame-check`、`ambiguity-check`、`golden-cases` 與案例檔讀取 |
| `boundary.py` | `boundary-guard`：Python 與 Rust 的 `checked_<fn>` |
| `receipt.py` | `receipt`：JSON 與 Markdown 收據 |
| `pretty.py` | 把合約子句印回 Zeta 原始碼 |

### 設計決定

- **單調性靠結構保證。** 插件回傳的物件沒有「判定」欄位，只有發現、細節與要附加的程式碼。最後的判定由 `cli.py` 與 `codegen.py` 以 AND 計算。插件拿到的語法樹是私有副本。
- **反例要重新核對。** 模型的值會先還原成一般數字，重建成常數，再代回未經改寫的合約，成立才回報。只有完整查詢的 `UNSAT` 能判定「已鎖定」或「唯一」，其餘一律是 `…_SOLVER_UNKNOWN`。小長度陣列只用來找反例。
- **`frame-check` 的定義**：輸入、回傳值與其他欄位都固定時，某個欄位還能有兩個合法值，就是漏鎖。只能一起變動的欄位給 `COUPLED_FIELDS_UNLOCKED` 警告，由 `ambiguity-check` 擋下。
- **`reject` 案例有兩種**：輸入違反 `requires`；或函式一定回傳 `false` 且狀態不變。後者會證明「回傳 `true`」和「回傳 `false` 但改了狀態」都不可能。
- **守衛碼只附加在後面。** 已驗證的程式碼是產物的前綴，逐位元組不變。量詞的範圍只從守衛條件推導，而且每個條件仍會當作過濾條件再檢查一次。
- **建置順序**：monitor → verify → 合約插件 → 守衛碼 → 目標編譯器 → 外部插件 → 收據 → 再次比對輸入檔 → 一次寫出全部檔案。任何一步失敗都不寫檔；之前成功的產物保持原樣。
- **鎖檔**：`lock --cases` 多寫一個 `golden_cases`（`count` 與 `sha256`），`schema_version` 不變。不帶 `--cases` 時，輸出與 v0.1 完全相同。`contract_sha256` 不涵蓋 `golden_cases`。

### 對現有範例的發現

`--profile deep` 在 `bank_transfer` 與 `order_settlement` 通過。另外三個 v0.1 範例的合約確實留有空間，這裡只記錄，沒有修改：

| 範例 | 發現 |
|---|---|
| `binary_search` | 有重複元素時，任何一個符合的索引都合法 |
| `ring_buffer` | `rb_push` 沒有約束 `mut rb` 的後態，新值以外的元素也沒有鎖定；`rb_find_marker` 有多個符合時不唯一 |
| `rbac_state_machine` | `record_auth_failure` 與 `escalate_role` 只約束回傳值，沒有約束 `mut` 參數的後態 |

### 實測結果

環境：Windows 11、Python 3.12.10、rustc 1.98.1。

- `python -m pytest -v --tb=short -p no:cacheprovider --basetemp=.venv/whole` → **540 passed in 98.67s**，零失敗、零跳過。既有 387 項，新增 `tests/test_v02_plugins.py` 153 項。
- 預設速度（不啟用插件，含啟動，7 次中位數，與 `e7c7e04` 交錯量測）：

  | 指令 | 舊版 | 新版 |
  |---|---|---|
  | audit bank_transfer | 598 ms | 607 ms |
  | audit order_settlement | 1010 ms | 1013 ms |
  | verify order_settlement | 1120 ms | 1124 ms |
  | verify ring_buffer | 1093 ms | 1112 ms |
  | build order_settlement（python） | 1142 ms | 1138 ms |

- 插件本身的時間：5 個範例的 `frame-check` 與 `ambiguity-check` 各在 0.3 秒內，`order_settlement` 的 14 個案例約 0.2 秒。
- 守衛碼差分測試：1,460 個隨機合約、20,440 組輸入，以 Z3 的語意為準。Python 完全一致。Rust 沒有放行任何違規輸入，只有 13 組合法輸入因 `i128` 溢位被保守拒絕。
- 合約插件對照暴力列舉：1,867 個小值域合約與 22,404 個案例，漏鎖、歧義、`accept`、`forbid_result`、`reject` 的判定全部正確。
- 突變測試：逐一拿掉 24 道防線，測試全部變紅。其中「含端點的量詞上界」原本沒有被抓到，已補上測試。
- WSL Ubuntu（Z3 以替身取代）：只執行外部插件的子行程部分。逾時、非零結束、訊號、輸出過量、引數切分都正確，孫行程會一併結束。

差分與突變腳本未納入版本控制。

### 已知限制

1. 外部插件以使用者的權限執行，不是沙箱。總線會發現它改了輸入檔或輸出檔，但管不到其他檔案。Linux 會結束同一行程群組的孫行程；Windows 上，插件正常結束後留下的孫行程可能繼續執行，並在建置結束後改動檔案。這時收據的 `artifact_sha256` 會對不上。
2. 內建插件在同一個行程內執行，只能在 Z3 查詢之間檢查時間。超時一定判失敗，但實際結束時間可能略晚於上限。
3. 收據沒有簽章，只能靠重算雜湊或重新建置來核對。
4. 守衛碼經過測試，但沒有經過證明。它不檢查 Rust 的 `int` 是否超出 `i64`，也無法防止其他執行緒在檢查後改動 Python 物件。
5. 量詞範圍只看守衛條件中的比較式。範圍寫在 `spec fn` 裡、藏在 `||` 之中，或需要乘法才推得出來時，會以 `GUARD_NOT_EXECUTABLE` 拒絕，要改寫合約才能產生守衛碼。
6. `ambiguity-check` 會擋下故意不唯一的合約，目前沒有逐函式的例外設定。
7. 黃金案例只能抓出案例涵蓋到的錯誤。
8. `zeta run-agent` 沒有插件選項。代理完成後，再以 `zeta build` 加上插件把關。
9. 第二輪列出的限制仍然有效。其中第 2 項可用 `boundary-guard` 處理，第 4 項的漏鎖欄位可用 `frame-check` 發現。

## Audit Round 3 (GPT-6.3 Astra)

從 `feat/v0.2-plugins` 的 `e15a413` 建立 `audit/astra-r3`。原有 540 項測試與五份範例合約皆未修改。

### 修正與審查

- `monitor_files` 比對完整的 `GoldenCases.lock_entry()`，案例數或 SHA-256 不符都回報 `CASES_LOCK_MISMATCH`。寫入擴充鎖檔前先執行讀取端的結構驗證。未提供案例檔時仍接受一般 v0.1 鎖檔，此時無法獨立核對案例數。
- 外部插件執行前區分不存在的輸出和不可讀或非一般檔案，後者會阻擋執行。執行後若輸出被換成目錄，回報 `PLUGIN_WROTE_OUTPUT`。空目錄可移除並還原原始位元組，非空目錄保留內容並報告還原失敗。檔案快照無法防止並行寫入。
- Python 與 Rust 守衛共用每次呼叫的量詞預算，布林量詞現在也會扣除兩步。Rust 可直接表示 `i128::MIN`。再次取負會溢位，Rust 拒絕呼叫，Python 使用任意精度整數。轉型仍依賴驗證器證明定義域。
- 檢查巢狀結構、空結構與空結構陣列。固定狀態下三個合約插件均通過，強制 Z3 回覆 `unknown` 時三者均回報錯誤。未發現需要修改 `contract_checks.py` 的差異。
- 以 CRLF 輸入重新計算四個檔案的 SHA-256，核對 JSON 與 Markdown，涵蓋檔名中的連續反引號。拒絕插件證據中溢位成無窮大的數字，JSON 收據會跳脫孤立的 Unicode 代理碼。

### 驗證紀錄

- Windows、Python 3.12.10、Z3 5.5.0、rustc 1.98.1。設定 `PYTHONPATH` 指向本工作區的 `src`。預設 pytest 暫存路徑遭拒，改用 `python -m pytest -v --basetemp=.venv/r3full`，結果為 `553 passed in 114.90s`。新增的 13 項測試都在 `tests/test_astra_audit_r3.py`，包含實際執行 Python 和 rustc 編譯的程式。
- 另以臨時差分程式比對兩個後端與 Z3，各 213 筆結果一致。涵蓋長度 0 至 4、元素為 -1、0、1 的所有陣列，以及 -10 到 10 和 i64 兩端的純量，檢查鏈式量詞界限、巢狀 spec fn、固定寬度量詞、轉型、負數除法與餘數。抽樣結果不能證明所有輸入等價，超過步數或 Rust 算術範圍時守衛仍會保守拒絕。

### Round 3 複驗與後續修正 (Claude Opus)

`feat/v0.2-plugins` 已快轉納入 `b3bb2a6`。逐一還原該 commit 的程式修改，`tests/test_astra_audit_r3.py` 每次都會失敗（只改註解的一處除外）。之後修正三個小問題：

- `CASES_LOCK_MISMATCH` 在案例數相同時改為說明「數量相同、內容不同」。原本會顯示 `expected 14 cases, got 14`。
- 還原輸出檔時一併還原檔案權限。原本在 Linux 上 `0755` 會變成 `0644`。寫回期間檔案只有擁有者能讀寫。
- `docs/zeta-lang.md` 補上 `PLUGIN_OUTPUT_UNREADABLE` 與另外 5 條漏寫的插件規則。新增測試會比對原始碼中的 `PLUGIN_*` 規則是否都寫在說明書裡。

驗證：

- 完整測試分成四份平行執行，共 **558 passed**，零跳過（Windows 11、Python 3.12.10、rustc 1.98.1）。新增 5 項，都在 `tests/test_astra_audit_r3.py`；既有測試的內容沒有修改。
- WSL Ubuntu（Z3 以替身取代）：改寫、換成符號連結、換成 FIFO、權限設為 `000` 之後，內容與權限都還原。完整 pytest 仍未在 Linux 上執行過。

已知限制：外部插件只改輸出檔的權限、不改內容時，不會被判為失敗，權限也不會還原。

## v0.3 Stage 1 (Claude Opus 5.6 — 24h Autonomous Sprint)

從 `main` 的 `83599a8` 建立 `feat/v0.3-stage1`。既有 558 項測試與五份範例的 `.zeta.spec`、`.zeta.lock.json`、`.zeta` 都沒有修改。設計假說、方案比較、38 條走不通的路與所有量測都在 `PROGRESS_V03.md`。

> 狀態：第一階段完成，等待 Astra Round 4。對 `main` 的 PR 由使用者決定要不要合併。

### 要解決的問題

證明只保證「程式符合合約」。合約寫錯時，v0.2 有 11/80 個小錯完全沒人發現。原因是結構性的：需求對不對，只有提出需求的人知道。工具不能代答，但可以決定該問哪幾題，並證明問完之後沒有剩下什麼。

### 新增內容

| 功能 | 命令 | 檔案 |
|---|---|---|
| 審計題卡：看不到合約，只判斷具體情境 | `zeta review words`、`ask`、`check`、`sign`、`show`；`--review` | `mutate.py`、`scenes.py`、`influence.py`、`edges.py`、`scales.py`、`instances.py`、`interp.py`、`review.py`、`review_page.*` |
| 兩人各寫一份合約，只問分歧（原創） | `zeta review diff` | `contract_diff.py` |
| 從回答反推合約該改哪裡；少了整條規則時自己追問，再把規則寫出來（原創） | `zeta review repair` | `repair.py` |
| 簽章鏈：審計員 → 鎖檔 → 收據，含退回舊版的偵測 | `zeta key new`、`zeta build --sign-key`、`zeta receipt verify --after` | `keys.py`、`chain.py` |
| 第二求解器 cvc5 與 SMT-LIB2 匯出 | `--plugin cross-check`、`zeta smt2 export` | `smt2.py`、`smt_worker.py`、`cross_check.py` |
| 差分轉譯校驗：產物與獨立的參考直譯器比對 | `--plugin translation-check` | `sampling.py`、`generated_runner.py`、`translation_check.py` |
| 證明換速度 | `--plugin proved-rust` | `proved_rust.py` |
| 迴圈不變量自動建議 | `zeta suggest` | `suggest.py` |

全部預設關閉。不使用時，載入的模組、輸出與產物都和 v0.2 相同。唯一的例外是修正 v0.2 的一個錯：元素是空 struct 的陣列，Rust 的 `len` 現在會檢查是否超過 64 位元（以前會變成負數）。

### 量化戰績

「漏網」是指合約真的寫錯、而且沒有任何人發現。審計員都是模擬的，只知道需求，看不到合約。三次考試的合約、手寫誤解與亂數種子都沒有拿來調整過引擎，下面是**第一次**執行的成績：

| 考卷 | 意思真的寫錯 | v0.2 完全沉默 | 加上審計題卡後漏網 | 題數中位數 |
|---|---|---|---|---|
| 第一次，`fresh`（里程碑 15 的程式） | 462 | 72（15.6%） | 2（0.4%） | 27 到 35 |
| 第二次，`sealed`（里程碑 16） | 445 | 70（15.7%） | 1（0.2%） | 19 |
| 第三次，`changing`（里程碑 17） | 491 | 87（17.7%） | 2（0.4%） | 19 |

五個漏網都已補上，並有永久測試。補上之後的成績不再是「沒見過的考卷」，所以不列在這裡。

| 其他實驗 | 結果 |
|---|---|
| 同一個誤解處處寫錯，範例與 `sealed` | 152 份：151 有衝突、1 只剩未答、0 沉默（v0.2 沉默 14） |
| 合約從頭到尾沒提到的規則（手寫） | 7／16 → 16／16 |
| 已用到的資料少了第二條規則（手寫） | 6／18 → 18／18 |
| 一次決定好幾件事，其中一件少了條件（隨機） | 224／300 → 300／300 |
| 單獨看都合理、合在一起不行的條件（隨機） | 195／240 → 240／240 |
| 算出來的數字少了上限、最低收費、級距（隨機） | 63／86 → 84／86 |
| 用代碼回答的函式少一條規則（隨機，收官時的新種子） | 58／73 → 70／73 |
| 忘掉的條件看的是這一項自己原本的值（隨機） | 71／80 → 80／80 |
| 五份範例與後兩份考卷，換新種子重跑最終版本（都看過，不是新考卷） | 298 份，真漏網 0（v0.2 沉默 40） |
| 引擎沒列出的意思改變，六份新領域合約（`unseen`，之前拿來改進過引擎） | 1393／1475 分辨得出（94.4%） |
| 兩人各寫一份、一份有錯，只問分歧 | 99／100，平均 1.3 題 |
| 兩份有**相同**的錯 | 0／20（方法的極限） |
| 隨機程式：證明器說通過、窮舉說有錯 | 0／3586 |
| cvc5 確認五份範例的證明義務 | 239／239 |
| 沒寫不變量的迴圈函式，沒看過的語料 | 13／15 |

最後一次大改（里程碑 18、19）之後，只重跑了其中一部分，樣本也比原訂的小。哪些數字來自哪個版本，`PROGRESS_V03.md` 每一節都有寫，重跑的在最後一節。

### 設計決定

- **回答是事實，不是意見。** 「付了 500 元、退 501 元，不合理」和任何合約無關，所以改版後仍然有效，也能拿去對照任何一份合約。
- **題目從六個方向來。** 近似錯誤（合約寫了什麼）、`matters`（合約沒提到什麼）、`decides` 與 `changes`（一次決定好幾件事時，每一件分開問：什麼會改變它、它會不會變）、`span`（每條界線都壓線時，以及一切都最有利時，還有沒有別的規則）、小中大的表格（上限、最低收費、級距）、`compared`（單獨看都合理，合在一起不行）。六者抓的錯誤不同，缺一種就有對應的基準會變差。
- **用代碼回答的函式，每種結果都問一次範圍。** 「其他都不變，年齡是多少時結果仍是 2（自動通過）？」有 n 種結果就問 n−1 種，因為意思不同一定牽動兩種結果。
- **考卷和教材分開。** 五份範例與 `benchmarks/unseen` 都用來改進過引擎。`benchmarks/fresh` 在里程碑 15 之後才第一次執行，那一次的成績才能代表新合約。它找出的漏網（忘了寫例外）補上之後，再寫 `benchmarks/sealed` 考第二次，漏網是某一種人的年齡上限；補上之後寫 `benchmarks/changing` 考第三次，專考會修改資料的合約，漏網是忘了看一項本來就會累加的數字。每次都找到一種新的形狀，所以漏檢率不是零，下一批合約多半還會再找到一種。三份考卷都用掉了，要新的誠實數字，請寫新的合約。
- **網頁不顯示被問那一項的數值。** 範圍題的情境總是剛好壓在合約的界線上，顯示出來等於給答案。
- **檢查端不信任題目。** `review check` 自己重算所有近似錯誤，自己重做 Z3 證明。紀錄檔裡的任何數字都不當成結論。
- **回答只能新增。** 改變主意時，新的一份要指名它取代哪一份。
- **判定不看電腦快慢。** 求解器的上限是工作量。同一份審查不會在你的電腦過、在 CI 不過。
- **`unknown`、逾時、缺套件、當機、格式錯誤一律 `FAIL`。** 每一種都有測試。
- **「沒有上限」是「存得下就可以」。** 由 Z3 證明再大就沒有任何存得下的結果，而且同樣的承諾在無限大的整數上做得到，才算數。數字從 `ensures` 算出，不看 `requires`。
- **快速 Rust 是附加，不是取代。** 原本的程式一個位元組都不變。`int` 運算要兩個求解器都證明塞得進 64 位元，才拿掉檢查。

### 給 Astra Round 4 的重點攻擊面

`prompts/security_auditor.md` 第 10 到 15 節有完整清單。我最想請你打的是：

1. **`scenes.py` 的「同義」判定。** 這是唯一會讓近似錯誤不經人確認就放行的地方，而且只靠 Z3。`mutate.py` 沒有想到的錯誤類型也會漏掉，找到一類就能擴大整個引擎。
2. **`influence.py`。** 它判定「合約有沒有用到這項資料」。說錯會放過忘了寫的規則，或退回正確的合約。最新的部分是 `decides`（這一項輸入會不會改變某一件結果）與 `changes`（這一項處理後會不會和原本不同）。題目只列出「會影響別的、但合約說不影響這一件」的輸入，篩選條件在 `Explorer.decisions`：有沒有一種忘掉的條件會被它篩掉？我自己就找到過一種（看自己原本的值）。某一件有兩個以上正確的值時不問，能不能利用這點？只談這一件的承諾單獨讀起來提到某一項時，答「會」一定被接受，這個寬容會不會太大？
3. **`edges.py`。** 它判定「從 18 到 64 會通過，40 除外」對合約來說是否成立，也判定一個情境算不算壓線。能不能用一份不壓線的紀錄湊過？求解器的疑問會不會被當成同意？代碼函式故意少問一種結果：有沒有一種錯誤只在那一種結果上看得出來？`mutate.py` 的 `answers_with_code` 把哪些函式誤認成（或漏認成）代碼函式？
4. **翻譯快取 `ContractModel._known`。** 近似錯誤和原合約共用翻譯好的條款。能不能讓兩個不同的條款、輔助函式或數值拿到同一把鑰匙？
5. **`instances.py` 與 `Influence.mixtures`。** 前者用有限個代入證明「沒有例子」，後者判定「哪些資料要互相對照」。前者有沒有可能比原式強？**這裡真的出過錯**：Z3 會把消失的運算式的編號發給下一個，快取因此拿到別的條款的結果，70 份有巢狀條款的隨機合約裡有 7 份放過了錯誤。隨機實驗沒發現，是重讀程式才找到的。其他用編號當鑰匙的地方（`contract_checks.py`、`smt2.py`、`edges.py`、`verifier.py`）我都查過，請再查一次。
6. **`Explorer.settled`。** 能不能寫一份合約，讓人為的上限被當成「存不下」？
7. **`proved_rust.py`。** 任何錯誤都是未定義行為。請找一組合法輸入，讓 `proved_*` 越界、溢位，或讓兩個參照指到同一個物件。
8. **`smt2.py` 的輸出器。** 印錯一個符號，cvc5 就可能確認另一個問題。
9. **`chain.py`。** 找一組檔案，換掉其中一環，`zeta receipt verify` 仍然通過。
10. **`review_page.js` 與詞彙表。** 網頁會不會洩漏合約怎麼寫？（這次就發現過一次：範圍題一直顯示著合約的界線。）詞彙表會不會讓人答錯題？

### 已知限制

- **沒有真人測試。** 所有「審計員」都是模擬的。真人多久會累、哪些題目會誤解，都還不知道。最大的範例 `order_settlement` 有 95 題，`rbac_state_machine` 有 76 題（同一個函式的情境合併成表格，所以畫面少得多）。
- **少掉的規則仍有看不見的形狀。** 規則同時看兩項資料，而且兩邊離合約現有的界線都很遠時，壓線的情境碰不到它。用代碼回答的函式，只有是非項目會和每條界線配對，代碼項目不會（題數會多將近一倍）。因此少了「A 而且 B 就拒絕」時可能沒有一個情境同時符合兩者，24 份隨機合約漏了 3 份。算出數字的函式靠表格，看不到單一數字的特例（「剛好 777 元免費」）與需要三項資料同時湊對的規則。漏掉的 `requires` 條件如果只牽涉本來就要互相對照的資料，`compared` 看不出來。陣列有幾項沒有範圍題（「超過 10 件要人工審核」忘了寫，可能看不出來）。把結果寫進資料而不是回傳的函式沒有範圍題（隨機實驗裡 49 個漏寫規則仍抓到 48 個）。需求牽涉到介面裡沒有的資料時，完全問不到。獨立寫第二份合約再用 `review diff`，可以補一部分。
- **改版後有一種題目會卡住。** 新版允許某一件事有好幾種結果時，和它衝突的舊回答會被重問，而照實答「不知道」就過不了（攻擊實驗的 6 份改版有 1 份）。這是擋得太嚴，不會放過錯誤。從頭審一次可以通過。
- **AI 代答分辨不出來。** 簽章只能證明是哪一把鑰匙簽的。
- **詞彙表由人撰寫。** 惡意的詞彙表可以誤導審計員。網頁一律同時顯示原始數值，紀錄裡有詞彙表的雜湊，但不判斷內容。
- **粗心的單一審計員**有小機率剛好答錯唯一能揭穿錯誤的那一題。重要的合約請用兩位。
- **兩個求解器共用同一個符號執行器。** `translation-check` 與隨機程式實驗（`benchmarks/fuzz_prover.py`）補這一塊，但都是測試，不是證明。隨機程式很小，只在大數字或長陣列才出現的錯看不到。
- **退回舊版**只有在保留上一份收據並使用 `--after` 時才偵測得到。
- **私鑰沒有密碼保護。**
- **`zeta suggest`** 只在小函式上量過。找不到不代表程式有錯。
- **出題要時間。** 小合約幾秒鐘。同時修改好幾個 struct 的合約（`order_settlement`、換班）在閒置的電腦上要半分鐘到一分多鐘，檢查也差不多。只有使用審計題卡時才需要等。
- **速度**：大部分的加速來自不複製陣列，不是來自拿掉檢查。

### 收官時的修正

- **`zeta audit` 不再看運氣。** 這是 v0.2 的程式，也是這個分支唯一會影響預設路徑判定的修改：Z3 答不出來時，換種子再問最多三次，每次十分之一的時間。問的是同一組條件，明確的答案才算數；全部答不出來仍是 `ERROR`。原因是 Linux CI 有一次退回了正確的 `order_settlement`。請 Astra 看 `auditor.py` 的 `_Solver`：重試會不會漏掉哪個條件？
- **防線總驗收**第一次有 10 項沒有測試發現：5 項是驗收表指錯測試檔，5 項真的缺測試。都已補上。

### 驗證紀錄

- Linux、Python 3.13.18、Z3 5.5.0、cvc5 1.5.0、rustc 1.100.1、Node 22：完整測試 **1223 passed**。
- Windows 11（里程碑 19，修正之前）：1208 passed。之後的 Windows 結果來自 CI。
- GitHub Actions：Linux 與 Windows 在 `f9b7c78` 都通過（之後只改文件）。
- 五份範例的 `.zeta.spec`、`.zeta.lock.json`、`.zeta` 與既有 558 項測試，和 `83599a8` 相比沒有任何修改；`examples/` 只多了一份詞彙表。
- 防線總驗收：**196 項全部有測試發現**。186 項來自同一次完整執行，其餘 10 項修正後單獨重跑。
- 沒有重跑、仍是舊版本數字的實驗：忘了欄位的大樣本、`consistent`、`repair_loop`，以及 `order_settlement` 與 `ring_buffer` 的攻擊實驗。

## Audit Round 4 (Astra)

Work began on `audit/astra-r4` from the available `feat/v0.3-stage1` tip `0f58610`. Both local refs pointed there. The requested `2a991be` was absent and the sandbox blocked fetching origin. This checkout had no `auditor._Solver`, so the auditor now routes both timeout spellings through a small Z3 wrapper without changing millisecond budgets.

### Findings and changes

- Rust storage bounds now apply to runtime parameters, loop havoc, array elements and call outputs, including nested fields. Quantifier binders and specification function parameters retain mathematical bounds. Proven nonliteral negation uses unchecked subtraction from zero. The regressions execute Python and Rust built with `rustc --edition=2021 -O -C debug-assertions=on -C overflow-checks=on`.
- At `i64::MAX`, the finite existential and universal guards can see the mathematical successor in checked i128 arithmetic. The checked addition in the fast body traps. The unbounded universal reproducer has no executable guard, so the test checks guard refusal and runs the fast function on a mathematically valid input. Guard arithmetic overflow and exhausted iteration budgets still refuse calls.
- Translation sampling previously allowed positive mathematical integers through `u64::MAX` into signed Rust arguments. It now checks nested argument types before counting executable samples and covered branches, keeps the full u64 range, and retains source faults. A function without a runnable input still fails.
- Contract comparison checks void postconditions with an empty outcome. Span answers require evidence of storage exhaustion and the requested outcome with widened storage. An explicit business cap or an unbounded input cannot supply that evidence. General spans without concrete inputs retain the submitted answer.
- Reviewer identity strips invisible characters. Receipt validation checks reviewer structure and session digests and counts distinct listed auditors. Decisions compare valid input pairs. Reviewer disagreements are checked per overlapping path while preserving the copied-input exception for Matters.
- Verified programs may export zero SMT queries. Oversized decimal conversion raises NotPrintable. Hint insertion uses the parser for loop conditions, repair uses token offsets, both wrap invalid rewrites, and review HTML uses one substitution pass.
- Windows denied creation of multiprocessing named pipes in the contract-error benchmark. On PermissionError only, a separate child writes the same evaluation into a temporary JSON file. Timeouts and crashes remain unknown. Defence selection also accepts the exact test filename so substring matches in unrelated descriptions do not select extra modules.

### Verification

Windows, Python 3.12.10, Z3 5.5.0, cvc5 1.5.0, rustc 1.98.1. The workspace virtual environment had an editable link to a different checkout. Commands used `PYTHONPATH=src` relative to each working copy.

- The final regression module contains 44 reproductions and three additional controls for existing defences. `python -m pytest -q tests/test_v03_astra_r4.py` yielded **44 failed, 3 passed in 8.88s** on an isolated archive of `0f58610` and **47 passed in 13.88s** on the audit branch.
- `python -m pytest -v tests/test_v03_questions.py::test_benchmark_runs tests/test_v03_astra_r4.py` yielded **45 passed in 53.25s** after the named-pipe fix, before the three additional controls.
- Before the approved correction, `python -m pytest -v tests -n 4 --basetemp=.venv/r4last --tb=short` yielded **1 failed, 1256 passed, 0 skipped in 803.51s**. The first unfiltered defence run also stopped at the same review control.
- The owner authorized changing one expected result in `tests/test_v03_review.py::test_no_limit_means_as_far_as_the_system_can_store_it`. An answer of no upper limit now conflicts with the explicit cap `x <= 9223372036854775000`. At `x = 9223372036854775001, y = 3`, both the input and `x + 5` fit i64. The cap alone makes the result false. The test still accepts the explicit cap. All other pre-existing tests and all examples remain unchanged.
- After that correction, the isolated review test passed in 56.97s. `python -m pytest -v tests -n 4 --basetemp=.venv/approvedpytest4 --tb=short` yielded **1257 passed in 981.70s, 0 failed, 0 skipped**.
- Five list mutations originally assigned to questions now run against the list tests. Three new controls detect four more mutations involving unknown answers, result-code identity and quantified weakening. All original mutations remain in the registry.
- The review control then passed. `python benchmarks/defences.py --only test_v03_review.py --jobs 7 --folder .venv/approved4` detected 34 of 35 mutations. The survivor let a refusal confirm a span corner. A new assertion in the Round 4 span coverage test caught it. The same mutation now runs there. `python benchmarks/defences.py --only test_v03_astra_r4.py --jobs 3 --folder .venv/approvedreg4` detected 24 of 24. Across the separate module runs, matching each current group and mutation name to a detected failure yielded **211 of 211 detected in 15 groups**.
- Final run after the additional span assertion, `python -m pytest -v tests -n 4 --basetemp=.venv/confirmedpytest4 --tb=short`, yielded **1257 passed in 871.50s, 0 failed, 0 skipped**.

### Rebase onto `2a991be` (`origin/feat/v0.3-stage1`)

- Rebased `audit/astra-r4` (`cbb2720`) cleanly onto `2a991be`, preserving all six cloud commits (`fe2d365..2a991be`) alongside all nine Round 4 fixes.
- Unified `auditor._Solver` so retry-with-other-seeds (`fe2d365`) also captures and forwards keyword `timeout=` arguments (`self._limit` updated for both positional and keyword calls).
- Deduplicated the `lists` group in `benchmarks/defences.py` (215 unique defences across 16 groups: 196 from `2a991be` + 19 new Round 4 defences; all 215 target patterns verified unique).
- Verification on `2a991be` + Round 4 (Windows, Python 3.12.10, Z3 5.5.0, cvc5 1.5.0, rustc 1.98.1):
  - `python -m pytest -n 6 tests --tb=short` → **1271 passed in 873.57s, 0 failed, 0 skipped**.
  - `python benchmarks/defences.py --only test_v03_audit.py --jobs 4` → **4 of 4 noticed**.
  - `python benchmarks/defences.py --only test_v03_astra_r4.py --jobs 4` → **24 of 24 noticed**.

## v0.4 "Beyond Rattle" (`feat/v0.4-beyond-rattle`)

Built on top of `v0.3.0` (`4f10e30`) without modifying any of the 5 locked v0.1–v0.3 examples or breaking any of the 215 existing defence mutations.

### Delivered Pillars

1. **Dual-Frontend Proof Independence & Minimal Counterexamples (`wp.py`, `smt_worker.py`, `verifier.py`, `registry.py`)**:
   - Independent Dijkstra-style Backward Weakest Precondition VC generator (`wp-cross-check` plugin for `verify` & `build`) with distinct entry `old` symbols, Flanagan-Saxe linear-size `If` summarization (handles 20 sequential `if`s / $2^{20}$ paths in milliseconds), and positive conjunction splitting.
   - Optional cvc5 1.5.0 Alethe proof generation & checking (`produce-proofs=true`, `proof-format-mode=alethe`, `check-proofs=true`, reporting `alethe_proof_checked` and `alethe_proof_sha256` honestly).
   - Bounded 250ms quantifier-free `z3.Optimize` counterexample minimization in `verifier.py` (minimizing `sum(|scalar|) + sum(len(arr))` with safe fallback to `solver.model()`).
2. **Language Power Leap (`enum`/`match`, `Map<K, V>`, Terminating Recursion)**:
   - `enum Name { V1, V2, ... }` + exhaustive `match` expressions (contextual `match` keyword preserving full backward compatibility with identifiers named `match`), verified in Z3, Backward WP + cvc5 Alethe, `auditor`, `interp`, `boundary-guard`, `translation-check`, Python (`Enum`), and Rust (`Copy + PartialOrd + Ord + Hash`).
   - First-class `Map<K, V>` with `Map { ... }`, `has_key(m, k)`, `get_or(m, k, d)`, `m[k]` (verified `map_key_present`), and `m[k] = v`, lowering to Python `dict` and Rust `::std::collections::BTreeMap` (`::alloc::collections::BTreeMap` under `--nostd`), with Z3 `Lambda` / `Store` model extraction and 2-entry parametric witness hints in `auditor.py`.
   - Verified direct & mutual terminating recursion via `fn ... decreases { ... }` (Tarjan SCC check requiring every function in a recursive cycle to declare `decreases`, proving `fn_decreases_nonneg` and `fn_decreases_strict`; unmeasured recursion remains rejected with `UNSUPPORTED_RECURSION`).
   - Existing `.zeta.lock.json` SHA-256 hashes remain byte-for-byte identical when `enum` and `fn.decreases` are unused.
3. **Review Engine Gaps Closed & Hardened Key Management (`edges.py`, `scenes.py`, `review.py`, `review_page.js`, `keys.py`, `chain.py`)**:
   - Range-constrained array length `len(a)` `Span` questions (`path = (..., "#")`), rendered in both `zh` and `en` in `review_page.js`, filtering out mere non-emptiness domain guards (`len > 0` / `>= 1`).
   - Pairwise (2-wise) condition pairing in `edges.py` `corners()` for code-returning functions with numeric limits so missing 2-condition interaction rules (`A && B ==> reject`) are caught.
   - Non-deterministic contract revision confirmation: `deck()` upgrades a previously deterministic `Case` to `Choice` when a revised contract permits multiple outcomes, and `standing()` supersedes the earlier `Case` only when the later `Choice` session cryptographically follows it.
   - Passphrase-encrypted Ed25519 PKCS#8 private keys (`--passphrase-env`, `--sign-key-passphrase-env`) and optional `revoked` public key list in `signers.json` enforced by `authenticate`, `builder_problem`, and `verify_receipt` (`REVIEW_KEY_REVOKED`, `RECEIPT_KEY_REVOKED`).
4. **Systems Packaging, `proved-rust` 2.0, `--auto-suggest` & New Examples (`proved_rust.py`, `codegen.py`, `agent.py`, `cli.py`, `examples/`)**:
   - `proved-rust` 2.0 borrows non-`mut` top-level `Array<T>` parameters as zero-copy slices `&[T]` and supports `--nostd`.
   - New verified-only build targets: `--target rust-crate` (`Cargo.toml` + `src/lib.rs` with `[package.metadata.zeta]`, checked via `cargo check --offline`) and `--target wasm` (`#[no_mangle] pub extern "C" fn zeta_export_*` C-ABI wrappers, emitting `.wasm` when `wasm32-unknown-unknown` is installed and validating with host `rustc` otherwise), plus `--nostd` (pure `#![no_std]` for scalar programs; `#![no_std]` + `extern crate alloc;` when `Array`/`Map` are used).
   - `zeta run-agent --auto-suggest`: invokes Houdini invariant discovery (`zeta suggest`) on loop verification failures and embeds discovered invariants/decreases/bugs directly into agent JSON & Markdown feedback.
   - Three new locked systems examples: `examples/protocol_frame`, `examples/verified_ledger`, and `examples/recursive_math`.

### Real `rustc -O` Speed Benchmark (Windows 11, `rustc 1.98.1`, 200,000 iterations)
- `binary_search` (`n = 4096`, `Array<i64>`): standard owned `Vec` = **1,002.4 ns** vs `proved-rust` 2.0 zero-copy `&[i64]` = **65.6 ns** (**15.3× speedup**).
- `payload_checksum` (`1024` bytes, `Array<u32>`): standard owned `Vec` = **257.5 ns** vs `proved-rust` 2.0 zero-copy `&[u32]` = **146.4 ns** (**1.8× speedup**).

### Verification Record (Windows 11, Python 3.12.10, Z3 5.5.0, cvc5 1.5.0, rustc 1.98.1, Node 24.13.0)
- `python -m pytest -n 6 tests --tb=short` → **1,307 passed in 425.67s, 0 failed, 0 skipped** (all 1,271 v0.3 tests + 36 new v0.4 tests across `test_v04_wp_and_optimize.py`, `test_v04_lang_features.py`, `test_v04_review_and_keys.py`, `test_v04_packaging_and_examples.py`).
- Static uniqueness check across all 215 entries in `benchmarks/defences.py`: **215/215 unique (`broken: 0`)**.
- Live defence mutation runs on touched groups:
  - `test_v03_audit.py`: **4 of 4 noticed**
  - `test_v03_chain.py`: **14 of 14 noticed**
  - `test_v03_lists.py`: **5 of 5 noticed**
  - `test_v03_proved_rust.py`: **9 of 9 noticed**
- `git diff v0.3.0 -- examples/bank_transfer.* examples/binary_search.* examples/rbac_state_machine.* examples/ring_buffer.* examples/order_settlement.*` → empty (all 5 locked v0.1–v0.3 examples untouched).

### Known Remaining Limitations (Honest Boundaries)
- `wasm32-unknown-unknown` binary emission requires installing that rustup target (`rustup target add wasm32-unknown-unknown`); without it, `--target wasm --compile-check` validates host Rust compilation and reports `wasm32_compiled: false`.
- `Map<K, V>` does not yet have a `len(m)` cardinality operator or `translation-check` random map harness (verified statically by both Z3 and Backward WP + cvc5 Alethe, plus direct unit/codegen tests).
- Unbounded `int` still lowers to checked `i64` in Rust unless proven to fit 64 bits by both solvers under `proved-rust`.

