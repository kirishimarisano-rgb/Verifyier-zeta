"use strict";
const T = {
  zh: {
    lang: "English", heading: "請你判斷這些情況", intro: [
      "每一題都是一個具體情況。先判斷送進來的資料合不合理，合理的話再寫出系統應該給的結果。",
      "「這筆訂單不能退款」也是一種結果，資料還是合理的。「訂單金額是負的」才是資料不合理，根本不該送進來。",
      "這裡不會顯示程式的內容，也沒有提示。有些題目的資料是故意寫錯的，所以請不要猜。",
      "不知道的時候請選「我不確定」。那代表規定沒有說清楚，比猜一個答案有用。"],
    again: "其中有些題目你以前答過。這不代表你答錯了，請重新判斷。", name: "你的名字", start: "開始", resume: "繼續", local: "答案只存在這台電腦的瀏覽器裡，不會送到網路上。",
    situation: "情況", ask: "送進來的資料合理嗎？", yes: "合理，系統要給出結果", no: "不合理，不該送進來", unsure: "我不確定", outcome: "系統應該給出什麼結果？",
    after: "處理之後", result: "回覆的結果", before: "原本", same: "沒有改變", allsame: "全部沒有改變", other: "其他值", any: "這一項不重要，什麼值都可以", vague: "我只知道應該接受，說不出確切的結果", need: "還沒填",
    choice: "下面每一種結果分別是對還是不對？可能不只一種是對的。", right: "對", wrong: "不對", option: "結果",
    limit: "其他都不變，這一項最小和最大可以是多少，資料才算合理？", limit_yes: "有合理的範圍", limit_no: "填什麼都不合理", low: "最小的合理值", high: "最大的合理值", nolow: "沒有下限", nohigh: "沒有上限", storable: "（系統存得下就可以）", varies: "可以變動的是這一項",
    matters: "下面的資料，如果只有這一項不一樣，結果會不同嗎？", mattersnote: "「結果」包含成功或失敗，也包含處理之後變成什麼樣子。只是照原樣記下來或帶過去，不算不同。",
    changes: "處理之後，下面哪些資料有可能變得跟原本不一樣？", changesnote: "只要在某一種情況下會變，就選「有可能變」。", moves: { yes: "有可能變", no: "永遠不變" },
    decides: "下面的資料，如果只有這一項不一樣，系統的回覆會不同嗎？", decidesout: n => `下面的資料，如果只有這一項不一樣，最後的「${n}」會不同嗎？`, decidesoutnote: "這一題只看最後的這一項，不看其他項目會不會變。本來就不合理的值不用管。", decidesnote: "這一題只看系統回覆什麼（就是其他題目裡的「回覆的結果」），不看資料處理之後變成什麼樣子。例如每借一本書，借出的次數就加一：只有當這個次數會影響能不能借時，才算會改變回覆。本來就不合理的值不用管。", answers: { yes: "可能不同", no: "一定一樣" },
    compared: "想知道送進來的資料合不合理，哪些項目必須互相對照？", comparednote: "例如訂票：每個去程日期都可以，每個回程日期也都可以，可是回程不能比去程早，所以這兩項要互相對照。結果不同不算，只看資料本身合不合理。", links: { alone: "單獨看就能判斷", others: "要和其他項對照" }, single: "只有一項沒辦法互相對照，請再選出跟它有關的項目。",
    effects: { result: "結果可能不同", valid: "有些值不能用，除此之外沒差", nothing: "沒差" },
    span: r => `其他都不變，只有這一項可以變動。什麼時候「${r}」會是「是」？`, spannote: "先看其他資料本身過不過得了：只要有一項已經會被擋下來，就選「填什麼都不會」。填了就不合理的值，也算「不會」。",
    ever: r => `哪些值有可能讓「${r}」是「是」？`, evernote: "其他資料你可以自由想像，填成最有利的樣子。只要有一種情況會是「是」，就算有可能；不管怎麼樣都會被拒絕的值，才算「不可能」。",
    aimspan: (r, v) => `其他都不變，只有這一項可以變動。什麼時候「${r}」會是 ${v}？`, aimspannote: v => `先看其他資料：如果光憑那些資料，結果就已經不可能是 ${v}，請選「填什麼都不會」。填了就不合理的值，也算「不會」。`,
    aimever: (r, v) => `哪些值有可能讓「${r}」是 ${v}？`, aimevernote: v => `其他資料你可以自由想像。只要有一種情況的結果會是 ${v}，就算有可能；不管怎麼樣都不會是 ${v} 的值，才算「不可能」。`, aimwill: "會",
    span_yes: "一段範圍", span_no: "填什麼都不會", span_other: "規則更複雜，不是一段範圍", span_low: "最小從多少開始", span_high: "最大到多少為止", gaps: "範圍裡的例外（沒有就留空，用逗號分開）", gap: "例外必須是範圍裡面的整數，不能重複", will: "會是「是」", wont: "不會", can: "有可能", cannot: "不可能",
    table: "每一列是一種情況。系統應該給出什麼結果？", tablenote: "照你知道的規定算，數字很大或很小時也一樣。送進來的資料本身就不合理時，按「不合理」。", constant: "每一列都一樣的資料", invalid: "不合理", doubt: "不確定", alone: "單獨看", back_table: "回到表格",
    reach: "這一項有可能出現哪些值？", possible: "會出現", never: "不會出現", back: "上一題", next: "下一題", overview: "全部題目", note: "想補充的話（可以不填）",
    finish: "檢查並匯出", left: n => `還有 ${n} 題沒有回答。`, all: "全部回答完了。匯出之後，把檔案交給請你審計的人。", export: "匯出答案", sign: "用我的金鑰簽名後匯出", make: "幫我建立一把金鑰",
    signing: "簽名可以證明這些答案真的是你給的，而且事後沒有人改過。", keynote: "已下載你的私鑰。請自己收好，不要交給任何人。請把下面這串公鑰交給專案負責人：", nokey: "這個瀏覽器不支援這種簽名。請先匯出，再請人用 zeta review sign 簽名。", badkey: "這個檔案不是可以使用的金鑰。",
    answered: "已回答", open: "未回答", t: "是", f: "否", empty: "空的", items: n => `共 ${n} 項`, within: name => `${name}裡面的內容（項數不變）`, lengthOf: name => `${name} 的項目數`, first: "編號從 0 開始", last: "之後每一項", longer: "項目變多時，多出來的每一項都和第一項一樣。", free: "裡面的項目你可以自由想像，填成最有利的樣子。",
    entries: n => `共 ${n} 筆`, key: "編號或名稱", entry: "內容", addentry: "加一筆", drop: "刪除這一筆", twice: "同一個編號或名稱出現兩次", add: "加一項", remove: "移除最後一項", integer: "請填整數", range: (a, b) => `這一項只能是 ${a} 到 ${b}`, order: "最小值比最大值還大", restart: "清除這一頁的答案", sure: "再按一次就會清除", of: "的", saved: "檔案已下載。"},
  en: {
    lang: "中文", heading: "Please judge these situations", intro: [
      "Each question describes one concrete situation. First judge whether the data is valid. If it is, write down the result the system should give.",
      "“This order cannot be refunded” is a result, and the data is still valid. “The order amount is negative” is invalid data that must never be sent in.",
      "You will not see the program, and there are no hints. Some questions contain wrong data on purpose, so please do not guess.",
      "If you do not know, choose “I am not sure”. That means a rule is unclear, which is more useful than a guess."],
    again: "You have answered some of these questions before. That does not mean you were wrong. Please judge them afresh.", name: "Your name", start: "Start", resume: "Continue", local: "Your answers stay in this browser. Nothing is sent over the network.",
    situation: "Situation", ask: "Is this data valid?", yes: "Valid, the system has to give a result", no: "Invalid, it must never be sent in", unsure: "I am not sure", outcome: "What result should the system give?",
    after: "Afterwards", result: "Result", before: "before", same: "unchanged", allsame: "Nothing changed here", other: "Another value", any: "This does not matter, any value is fine", vague: "I only know that it is acceptable, not exactly what comes out", need: "not filled in",
    choice: "Is each of these results right or wrong? More than one can be right.", right: "Right", wrong: "Wrong", option: "Outcome",
    limit: "Everything else stays the same. What is the smallest and the largest valid value of this one?", limit_yes: "There is a valid range", limit_no: "No value is valid", low: "Smallest valid value", high: "Largest valid value", nolow: "No lower limit", nohigh: "No upper limit", storable: " (as far as the system can store it)", varies: "this is the one that varies",
    matters: "If only this one item were different, could something else come out?", mattersnote: "What comes out includes success or failure, and how things are afterwards. Being stored or passed along unchanged does not count.",
    changes: "Which of these can be different afterwards?", changesnote: "If it changes in at least one situation, choose “Can change”.", moves: { yes: "Can change", no: "Never changes" },
    decides: "If only this one item were different, could the system answer something else?", decidesout: n => `If only this one item were different, could “${n}” be another one in the end?`, decidesoutnote: "This is only about how this one item ends up, not about the others. Leave aside values that would be invalid.", decidesnote: "This is only about the answer (what other questions call the result), not about how the data looks afterwards. Say every loan of a book is counted: the count changes the answer only if it decides whether the book can be lent. Leave aside values that would be invalid.", answers: { yes: "Can be different", no: "Stays the same" },
    compared: "To see whether the data is valid, which items have to be compared with each other?", comparednote: "Think of booking a flight. Any departure date is fine and any return date is fine, but the return cannot be before the departure, so these two have to be compared. Different results do not count, only whether the data itself is valid.", links: { alone: "Can be judged on its own", others: "Has to be compared with others" }, single: "One item alone cannot be compared. Please also mark what it depends on.",
    effects: { result: "The result can differ", valid: "Some values are invalid, otherwise no difference", nothing: "No difference" },
    span: r => `Everything else stays the same. For which values of this one is “${r}” yes?`, spannote: "First look at everything else: if any of it is already a reason to refuse, choose “Never”. Values that would be invalid count as not yes.",
    ever: r => `For which values can “${r}” be yes at all?`, evernote: "Imagine everything else as favourable as you like. If there is any case in which it is yes, the value counts. Only values that are always refused count as not yes.",
    aimspan: (r, v) => `Everything else stays the same. For which values of this one is “${r}” ${v}?`, aimspannote: v => `First look at everything else: if it already rules out the result ${v}, choose “Never”. Values that would be invalid do not count either.`,
    aimever: (r, v) => `For which values can “${r}” be ${v} at all?`, aimevernote: v => `Imagine everything else as you like. If there is any case in which the result is ${v}, the value counts.`, aimwill: "yes",
    span_yes: "A range", span_no: "Never", span_other: "It is more complicated than a range", span_low: "Smallest such value", span_high: "Largest such value", gaps: "Exceptions within the range (separated by commas, or empty)", gap: "Exceptions have to be different whole numbers inside the range", will: "yes", wont: "not yes", can: "Possible", cannot: "Always refused",
    table: "Every row is one situation. What result should the system give?", tablenote: "Go by the rules you know, also when a number is very large or very small. If the data itself is invalid, choose “Invalid”.", constant: "The same in every row", invalid: "Invalid", doubt: "Not sure", alone: "Details", back_table: "Back to the table",
    reach: "Which values can occur here at all?", possible: "Can occur", never: "Never", back: "Back", next: "Next", overview: "All questions", note: "Anything to add? (optional)",
    finish: "Check and export", left: n => `${n} question(s) are still open.`, all: "All questions are answered. Export the file and give it to the person who asked you.", export: "Export answers", sign: "Sign with my key and export", make: "Create a key for me",
    signing: "A signature proves that these answers are yours and that nobody changed them afterwards.", keynote: "Your private key was downloaded. Keep it to yourself. Give this public key to the project owner:", nokey: "This browser cannot make such signatures. Export the file and have it signed with zeta review sign.", badkey: "This file is not a usable key.",
    answered: "answered", open: "open", t: "yes", f: "no", empty: "empty", items: n => `${n} item(s)`, within: name => `What is in ${name} (with the same number of items)`, lengthOf: name => `Number of items in ${name}`, first: "numbered from 0", last: "every further item", longer: "If there are more items, each further one is like the first.", free: "Imagine the items in it as favourable as you like.",
    entries: n => `${n} entr${n === 1 ? "y" : "ies"}`, key: "number or name", entry: "what it holds", addentry: "Add an entry", drop: "Remove this entry", twice: "The same number or name appears twice", add: "Add an item", remove: "Remove the last item", integer: "Enter a whole number", range: (a, b) => `This can only be ${a} to ${b}`, order: "The smallest value is larger than the largest", restart: "Clear the answers on this page", sure: "Press again to clear", of: " / ", saved: "The file was downloaded."},
};
const D = JSON.parse(document.getElementById("data").textContent);
const KEY = "zeta-review:" + D.id;
let state = { name: D.reviewer, lang: "zh", at: -1, answers: {} };
try { const old = JSON.parse(localStorage.getItem(KEY)); if (old && old.answers) state = { ...state, ...old }; } catch (_) { /* a private window has no storage */ }
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(state)); } catch (_) { /* see above */ } };
const t = k => T[state.lang][k];

// ----- small helpers -----
function h(tag, props, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props || {})) {
    if (k.startsWith("on")) e.addEventListener(k.slice(2), v);
    else if (k === "value" || k === "disabled" || k === "htmlFor") e[k] = v;
    else if (v !== null && v !== undefined) e.setAttribute(k, v);
  }
  for (const kid of kids.flat(9)) if (kid !== null && kid !== undefined) e.append(kid);
  return e;
}
const choose = (label, on, act) => h("button", { type: "button", "aria-pressed": String(on), onclick: act }, label);
const copy = v => JSON.parse(JSON.stringify(v));
const words = (map, name) => (map && map[name]) || {};
const label = (w, name) => w.name || name.replaceAll("_", " ");
const at = (value, path) => path.reduce((v, k) => (v === undefined || v === null ? undefined : v[k]), value);
/** "State::Open" is shown under the name from the words file, or as it stands in the contract. */
const variant = (value, type) => words(words(D.words.enums, type.name).variants, value.split("::").pop()) || "";
const called = (value, type) => { const name = variant(value, type); return typeof name === "string" && name ? name : value.split("::").pop().replaceAll("_", " "); };
/** Entries of a map in an order that does not depend on who wrote them. */
const entriesOf = (value, type) => Object.entries(value).sort(([a], [b]) => type.key.t === "int" ? (BigInt(a) < BigInt(b) ? -1 : 1) : type.key.t === "enum" ? type.key.variants.indexOf(a) - type.key.variants.indexOf(b) : a < b ? -1 : 1);
const keyOf = (text, type) => type.t === "bool" ? text === "true" : text;
const alike = (a, b) => { const fixed = v => Array.isArray(v) ? v.map(fixed) : v && typeof v === "object" ? Object.keys(v).sort().map(k => [k, fixed(v[k])]) : v; return JSON.stringify(fixed(a)) === JSON.stringify(fixed(b)); };
const isInt = s => /^-?\d+$/.test(s);
function grouped(s) { const m = /^(-?)(\d+)$/.exec(s); return m ? m[1] + m[2].replace(/\B(?=(\d{3})+$)/g, ",") : s; }
/** "12345" with scale 100 and unit "NTD" also reads as "123.45 NTD". */
function meaning(s, w) {
  if (!isInt(s)) return "";
  if (w.values && w.values[s]) return w.values[s];
  if (!w.unit) return "";
  if (!w.scale || w.scale === 1) return w.unit;
  const n = BigInt(s), a = n < 0n ? -n : n, sc = BigInt(w.scale), digits = String(w.scale).length - 1;
  const rest = String(a % sc).padStart(digits, "0").replace(/0+$/, "");
  return `= ${n < 0n ? "-" : ""}${grouped(String(a / sc))}${rest ? "." + rest : ""} ${w.unit}`;
}

// ----- showing values -----
/** The first and last positions of equal items next to each other. Up to three are still shown one by one. */
function runs(list) {
  const found = [], texts = list.map(v => JSON.stringify(v));
  for (let from = 0, to; from < list.length; from = to + 1) {
    to = from;
    while (to + 1 < list.length && texts[to + 1] === texts[from]) to++;
    if (to - from < 3) to = from;
    found.push([from, to]);
  }
  return found;
}
/** The value of the item in question stays hidden. It is often exactly the limit in the contract, and nobody should copy that. */
const moving = () => h("span", { class: "changed" }, `（${t("varies")}）`);
function show(value, type, w, open, path = "") {
  if (open !== undefined && path === open) return moving();
  if (type.t === "bool") return h("span", {}, value ? t("t") : t("f"));
  if (type.t === "int") { const m = meaning(value, w || {}); return h("span", {}, grouped(value), m ? h("span", { class: "hint" }, "  " + m) : null); }
  if (type.t === "enum") return h("span", {}, called(value, type));
  if (type.t === "map") {
    const entries = entriesOf(value, type);
    if (!entries.length) return h("span", {}, t("empty"));
    return h("div", { class: "nested" }, h("div", { class: "hint" }, t("entries")(entries.length)),
      h("dl", { class: "values" }, entries.map(([k, v]) => [h("dt", {}, show(keyOf(k, type.key), type.key)), h("dd", {}, show(v, type.of, w))])));
  }
  if (type.t === "array" && open !== undefined && open === path + ".#") {
    // The number of items is what is asked about. So this shows the items and what would follow, and never where the list ends.
    if (!value.length) return h("div", { class: "nested" }, moving(), h("div", { class: "hint" }, t("free")));
    let end = value.length;
    while (end > 1 && alike(value[end - 1], value[0])) end--;
    return h("div", { class: "nested" }, moving(), h("div", { class: "hint" }, `${t("longer")} (${t("first")})`),
      h("dl", { class: "values" }, value.slice(0, end).map((v, i) => [h("dt", {}, `#${i}`), h("dd", {}, show(v, type.of, w))]), h("dt", {}, t("last")), h("dd", {}, show(value[0], type.of, w))));
  }
  if (type.t === "array") {
    if (!value.length) return h("span", {}, t("empty"));
    return h("div", { class: "nested" }, h("div", { class: "hint" }, `${t("items")(value.length)} (${t("first")})`),
      h("dl", { class: "values" }, runs(value).map(([from, to]) => [h("dt", {}, from === to ? `#${from}` : `#${from} – #${to}`), h("dd", {}, show(value[from], type.of, w))])));
  }
  const ws = words(D.words.structs, type.name).fields;
  return h("div", { class: "nested" }, h("dl", { class: "values" }, type.fields.map(([n, ft]) => {
    const here = path ? path + "." + n : n, w2 = words(ws, n);
    return [h("dt", { title: w2.text }, label(w2, n)), h("dd", {}, show(value[n], ft, w2, open, here))];
  })));
}
function situation(q, open) {
  const f = D.functions[q.function], w = words(D.words.functions, q.function);
  if (!f.params.length) return null;
  return [h("h3", {}, t("situation")), h("dl", { class: "values" }, f.params.map(([n, type]) => {
    const w2 = words(w.inputs, n);
    return [h("dt", { title: w2.text }, label(w2, n), w2.text ? h("div", { class: "hint" }, w2.text) : null),
      h("dd", {}, show(q.inputs[n], type, w2, open, n))];
  }))];
}

// ----- filling in values: a draft holds strings, booleans, or null for "not filled in"; a map is a list of [key, value] -----
function draftOf(value, type) {
  if (type.t === "map") return entriesOf(value, type).map(([k, v]) => [keyOf(k, type.key), draftOf(v, type.of)]);
  if (type.t === "array") return value.map(v => draftOf(v, type.of));
  if (type.t === "struct") return Object.fromEntries(type.fields.map(([n, ft]) => [n, draftOf(value[n], ft)]));
  return value;
}
function blank(type) { return type.t === "struct" ? Object.fromEntries(type.fields.map(([n, ft]) => [n, blank(ft)])) : null; }
function problem(value, type) {
  if (value === null || value === undefined || value === "") return t("need");
  if (type.t === "bool") return typeof value === "boolean" ? null : t("need");
  if (type.t === "int") {
    if (!isInt(value)) return t("integer");
    if ((type.min !== null && BigInt(value) < BigInt(type.min)) || (type.max !== null && BigInt(value) > BigInt(type.max))) return t("range")(grouped(type.min), grouped(type.max));
    return null;
  }
  if (type.t === "enum") return type.variants.includes(value) ? null : t("need");
  if (type.t === "map") {
    const missing = value.map(([k, v]) => problem(k, type.key) || problem(v, type.of)).find(Boolean);
    return missing || (new Set(value.map(([k]) => String(k))).size < value.length ? t("twice") : null);
  }
  if (type.t === "array") return value.map(v => problem(v, type.of)).find(Boolean) || null;
  return type.fields.map(([n, ft]) => problem(value[n], ft)).find(Boolean) || null;
}
function numberInput(value, type, w, set, name) {
  const hint = h("span", { class: "hint" }), error = h("span", { class: "error", role: "alert" });
  const update = v => { hint.textContent = v ? [grouped(v) !== v ? grouped(v) : "", meaning(v, w)].filter(Boolean).join("  ") : ""; error.textContent = v ? problem(v, type) || "" : ""; };
  const input = h("input", { type: "text", class: "num", inputmode: "numeric", autocomplete: "off", "aria-label": name, value: value || "", oninput: e => {
    const v = e.target.value.replace(/[\s,_]/g, "").replace(/[０-９]/g, d => String.fromCharCode(d.charCodeAt(0) - 0xFEE0)).replace(/^[−－]/, "-").replace(/^(-?)0+(?=\d)/, "$1").replace(/^-0$/, "0");
    set(v); update(v);
  } });
  update(value);
  return h("div", { class: "row" }, input, hint, error);
}
function editor(value, type, w, set, redraw, name) {
  if (type.t === "bool") return h("div", { class: "row" }, [true, false].map(b => choose(b ? t("t") : t("f"), value === b, () => { set(b); redraw(); })));
  if (type.t === "int") {
    if (!w.values) return numberInput(value, type, w, set, name);
    const known = value !== null && w.values[value] !== undefined, pick = v => () => { set(v); redraw(); };
    return h("div", { class: "row" }, Object.keys(w.values).sort((a, b) => Number(a) - Number(b)).map(v => choose(`${v} ${w.values[v]}`, value === v, pick(v))),
      choose(t("other"), value !== null && !known, pick("")), value !== null && !known ? numberInput(value, type, {}, set, name) : null);
  }
  if (type.t === "enum") return h("div", { class: "row" }, type.variants.map(v => choose(called(v, type), value === v, () => { set(v); redraw(); })));
  if (type.t === "map") {
    const list = value || [], put = () => { set(list); redraw(); }, double = value && problem(value, type) === t("twice");
    return h("div", { class: "nested" }, h("div", { class: "hint" }, value ? t("entries")(list.length) : t("need")),
      list.map((pair, i) => h("div", { class: "nested" }, h("div", { class: "row" }, h("span", { class: "hint" }, t("key")), editor(pair[0], type.key, {}, k => { pair[0] = k; set(list); }, redraw, `${name} ${t("key")} ${i + 1}`)),
        h("div", { class: "row" }, h("span", { class: "hint" }, t("entry")), editor(pair[1], type.of, w, v => { pair[1] = v; set(list); }, redraw, `${name} ${t("entry")} ${i + 1}`)),
        h("button", { type: "button", class: "small", onclick: () => { list.splice(i, 1); put(); } }, t("drop")))),
      double ? h("div", { class: "error", role: "alert" }, t("twice")) : null,
      h("div", { class: "row" }, h("button", { type: "button", class: "small", onclick: () => { list.push([blank(type.key), blank(type.of)]); put(); } }, t("addentry")),
        list.length ? null : h("button", { type: "button", class: "small", "aria-pressed": String(!!value), onclick: () => { set([]); redraw(); } }, t("empty"))));
  }
  if (type.t === "array") {
    const list = value || [];
    return h("div", { class: "nested" }, h("div", { class: "hint" }, value ? `${t("items")(list.length)} (${t("first")})` : t("need")),
      list.map((v, i) => h("div", { class: "row" }, h("span", { class: "hint" }, `#${i}`), editor(v, type.of, w, n => { list[i] = n; set(list); }, redraw, `${name} #${i}`))),
      h("div", { class: "row" }, h("button", { type: "button", class: "small", onclick: () => { set([...list, blank(type.of)]); redraw(); } }, t("add")),
        list.length ? h("button", { type: "button", class: "small", onclick: () => { set(list.slice(0, -1)); redraw(); } }, t("remove")) : h("button", { type: "button", class: "small", "aria-pressed": String(!!value), onclick: () => { set([]); redraw(); } }, t("empty"))));
  }
  return h("div", {}, type.fields.map(([n, ft]) => { const w2 = words(words(D.words.structs, type.name).fields, n); return h("div", { class: "leaf" }, h("span", { class: "name" }, label(w2, n)), editor(value[n], ft, w2, v => { value[n] = v; set(value); }, redraw, label(w2, n))); }));
}
/** The parts of an outcome that are judged one by one: scalars, arrays and maps, reached through struct fields. */
function parts(q) {
  const f = D.functions[q.function], w = words(D.words.functions, q.function), found = [];
  const walk = (path, type, w2, group) => {
    if (type.t === "struct") for (const [n, ft] of type.fields) walk([...path, n], ft, words(words(D.words.structs, type.name).fields, n), group);
    else found.push({ path, type, w: w2, group, before: path[0] === "result" ? undefined : at(q.inputs, path) });
  };
  if (f.result) walk(["result"], f.result, w.result || {}, t("result"));
  for (const [n, type] of f.params) if (f.mutable.includes(n)) walk([n], type, words(w.inputs, n), `${label(words(w.inputs, n), n)} (${t("after")})`);
  return found;
}

// ----- one question -----
const answerOf = i => state.answers[D.questions[i].id] || (state.answers[D.questions[i].id] = { note: "" });
function complete(i) {
  const q = D.questions[i], a = state.answers[q.id];
  if (!a) return false;
  if (a.unsure) return true;
  if ((q.kind === "span" || q.kind === "limit") && a.complex) return !q.values;
  if (q.kind === "reach" || q.kind === "span" && q.values) return q.values.every(v => a.codes && typeof a.codes[v] === "boolean");
  if (q.kind === "matters") return q.paths.every(p => a.matters && t("effects")[a.matters[p.join(".")]]);
  if (q.kind === "changes") return q.paths.every(p => a.moves && t("moves")[a.moves[p.join(".")]]);
  if (q.kind === "decides") return q.paths.every(p => a.answers && t("answers")[a.answers[p.join(".")]]);
  if (q.kind === "compared") return q.paths.every(p => a.links && t("links")[a.links[p.join(".")]]) && !lonely(q, a);
  if (a.allowed === false) return true;
  if (a.allowed !== true) return false;
  if (q.kind === "case" && a.vague) return true;
  if (q.kind === "limit" || q.kind === "span") return !limitProblem(q, a);
  if (q.kind === "choice") return q.options.every((_, k) => a.right && typeof a.right[k] === "boolean");
  return parts(q).every(p => { const s = (a.parts || {})[p.path.join(".")]; return s && (s.open || !problem(s.value, p.type)); });
}
/** Exactly one item marked, although all items are shown. */
function lonely(q, a) {
  const count = type => type.t === "struct" ? type.fields.reduce((n, [, ft]) => n + count(ft), 0) : 1;
  return q.paths.filter(p => a.links && a.links[p.join(".")] === "others").length === 1 && q.paths.length === D.functions[q.function].params.reduce((n, [, type]) => n + count(type), 0);
}
function limitWords(q, path = q.path) {
  let type = Object.fromEntries(D.functions[q.function].params)[path[0]], w = words(words(D.words.functions, q.function).inputs, path[0]);
  const names = [label(w, path[0])];
  for (const n of path.slice(1)) { if (n === "[]") return [{}, t("within")(names.join(t("of"))), type.of]; if (n === "#") return [{}, t("lengthOf")(names.join(t("of"))), { t: "int", min: "0", max: null }]; w = words(words(D.words.structs, type.name).fields, n); names.push(label(w, n)); type = Object.fromEntries(type.fields)[n]; }
  return [w, names.join(t("of")), type];
}
/** The name of the part of the outcome that a question is about. */
function outputWords(q) {
  const [root, ...rest] = q.output, f = D.functions[q.function], w = words(D.words.functions, q.function), names = [root === "result" ? t("result") : label(words(w.inputs, root), root)];
  let type = root === "result" ? f.result : Object.fromEntries(f.params)[root];
  for (const n of rest) { names.push(label(words(words(D.words.structs, type.name).fields, n), n)); type = Object.fromEntries(type.fields)[n]; }
  return names.join(t("of"));
}
function limitProblem(q, a) {
  const wide = { t: "int", min: null, max: null };
  for (const [v, none] of [[a.low, a.nolow], [a.high, a.nohigh]]) if (!none) { const p = problem(v, wide); if (p) return p; }
  if (!a.nolow && !a.nohigh && BigInt(a.low) > BigInt(a.high)) return t("order");
  return gapProblem(a);
}
const gapsOf = a => (a.gaps || "").replace(/[０-９]/g, d => String.fromCharCode(d.charCodeAt(0) - 0xFEE0)).replace(/[−－]/g, "-").split(/[,，、;\s]+/).filter(Boolean);
function gapProblem(a) {
  const gaps = gapsOf(a);
  if (!gaps.every(isInt)) return t("gap");
  const all = gaps.map(BigInt);
  return new Set(all).size < all.length || all.some(g => !a.nolow && g <= BigInt(a.low) || !a.nohigh && g >= BigInt(a.high)) ? t("gap") : null;
}
function verdict(a, redraw) {
  const set = change => { Object.assign(a, change); redraw(); };
  return h("div", { class: "row" }, choose(t("yes"), a.allowed === true && !a.unsure, () => set({ allowed: true, unsure: false })),
    choose(t("no"), a.allowed === false && !a.unsure, () => set({ allowed: false, unsure: false })), choose(t("unsure"), !!a.unsure, () => set({ unsure: true, allowed: undefined })));
}
function outcomeForm(q, a, redraw) {
  a.parts = a.parts || {};
  const all = parts(q), draft = p => { const id = p.path.join("."); return a.parts[id] || (a.parts[id] = { value: null, open: false }); };
  const groups = [...new Set(all.map(p => p.group))].map(g => all.filter(p => p.group === g));
  return [h("h3", {}, t("outcome")), groups.map(group => {
    const old = group.filter(p => p.before !== undefined), last = p => p.path[p.path.length - 1];
    const title = group[0].path.length > 1 || group[0].path[0] !== "result" ? h("div", { class: "row" }, h("h3", {}, group[0].group),
      old.length > 1 ? h("button", { type: "button", class: "small", onclick: () => { for (const p of old) Object.assign(draft(p), { value: copy(draftOf(p.before, p.type)), open: false }); redraw(); } }, t("allsame")) : null) : null;
    return [title, group.map(p => {
      const s = draft(p), name = label(p.w, last(p) === "result" ? t("result") : last(p));
      return h("div", { class: "leaf" }, h("span", { class: "name" }, name, p.before !== undefined && p.type.t !== "array" && p.type.t !== "map" ? h("span", { class: "hint" }, `  (${t("before")} `, show(p.before, p.type, p.w), ")") : null),
        h("div", { class: "row" }, s.open ? null : editor(s.value, p.type, p.w, v => { s.value = v; save(); progress(); }, redraw, name),
          p.before !== undefined && !s.open ? h("button", { type: "button", class: "small", onclick: () => { s.value = copy(draftOf(p.before, p.type)); redraw(); } }, t("same")) : null,
          h("label", { class: "soft" }, box(s.open, v => { s.open = v; redraw(); }), " " + t("any"))));
    })];
  })];
}
function box(on, set) { const e = h("input", { type: "checkbox", onchange: ev => set(ev.target.checked) }); e.checked = on; return e; }
function body(q, a, redraw, first = true) {
  const about_result = words(D.words.functions, q.function).result || {}, answers = D.functions[q.function].result, which = q.kind !== "span" || q.result === undefined ? null : answers.t === "enum" ? `「${called(q.result, answers)}」` : (m => m ? `「${m}」(${q.result})` : String(q.result))(meaning(String(q.result), about_result));
  const loose = free(q), note = () => !first ? null : h("p", { class: "soft" }, which === null ? t(loose ? "evernote" : "spannote") : t(loose ? "aimevernote" : "aimspannote")(which)), about = () => loose ? null : situation(q, q.path.join("."));
  const asks = () => t((which === null ? "" : "aim") + (loose ? "ever" : "span"))(label(about_result, t("result")), which);
  if (q.kind === "reach" || q.kind === "span" && q.values) {
    const [w, name, type] = limitWords(q), span = q.kind === "span", [will, wont] = loose ? ["can", "cannot"] : span ? [which === null ? "will" : "aimwill", "wont"] : ["possible", "never"];
    a.codes = a.codes || {};
    return [span ? about() : null, h("h3", {}, `${name}: ${span ? asks() : t("reach")}`), span ? note() : null, h("div", { class: "codes" }, q.values.map(v => h("div", { class: "code" }, type.t === "bool" ? show(v === "1", type) : type.t === "enum" ? show(v, type) : show(v, { t: "int" }, w), h("div", { class: "row" },
      choose(t(will), !a.unsure && a.codes[v] === true, () => { a.unsure = false; a.codes[v] = true; redraw(); }), choose(t(wont), !a.unsure && a.codes[v] === false, () => { a.unsure = false; a.codes[v] = false; redraw(); }))))),
      h("p", {}, choose(t("unsure"), !!a.unsure, () => { a.unsure = !a.unsure; redraw(); }))];
  }
  if (q.kind === "matters" || q.kind === "changes" || q.kind === "decides" || q.kind === "compared") {
    const [key, options] = { matters: ["matters", "effects"], changes: ["moves", "moves"], decides: ["answers", "answers"], compared: ["links", "links"] }[q.kind], said = a[key] = a[key] || {};
    const pick = (id, v) => () => { a.unsure = false; said[id] = v; redraw(); };
    const about = q.output ? "decidesout" : q.kind;
    return [h("h3", {}, q.output ? t(about)(outputWords(q)) : t(about)), h("p", { class: "soft" }, t(about + "note")), h("div", { class: "codes" }, q.paths.map(p => {
      const [w, name] = limitWords(q, p), id = p.join(".");
      return h("div", { class: "code" }, h("span", {}, name, w.text ? h("div", { class: "hint" }, w.text) : null), h("div", { class: "row" },
        Object.entries(t(options)).map(([k, text]) => choose(text, !a.unsure && said[id] === k, pick(id, k)))));
    })), q.kind === "compared" && !a.unsure && lonely(q, a) ? h("p", { class: "error", role: "alert" }, t("single")) : null, h("p", {}, choose(t("unsure"), !!a.unsure, () => { a.unsure = !a.unsure; redraw(); }))];
  }
  if (q.kind === "limit" || q.kind === "span") {
    const [w, name, type] = limitWords(q), vast = end => end && (BigInt(end) > 10n ** 15n || BigInt(end) < -(10n ** 15n)) ? t("storable") : "", end = (key, none, title, noneText) => h("div", { class: "leaf" }, h("span", { class: "name" }, title),
      a[none] ? null : numberInput(a[key], { t: "int", min: null, max: null }, w, v => { a[key] = v; save(); progress(); }, title), h("label", { class: "soft" }, box(!!a[none], v => { a[none] = v; redraw(); }), " " + noneText));
    const span = q.kind === "span", set = (allowed, complex, unsure) => () => { Object.assign(a, { allowed, complex, unsure }); redraw(); }, error = h("span", { class: "error", role: "alert" });
    const check = () => { error.textContent = a.gaps && !problem(a.nolow ? "0" : a.low, { t: "int", min: null, max: null }) && !problem(a.nohigh ? "0" : a.high, { t: "int", min: null, max: null }) ? gapProblem(a) || "" : ""; };
    check();
    return [span ? about() : situation(q, q.path.join(".")), h("h3", {}, `${name}: ${span ? asks() : t("limit")}`), span ? note() : null,
      h("div", { class: "row" }, choose(t(span ? "span_yes" : "limit_yes"), a.allowed === true, set(true, false, false)), choose(t(span ? "span_no" : "limit_no"), a.allowed === false, set(false, false, false)),
        choose(t("span_other"), !!a.complex, set(undefined, true, false)), choose(t("unsure"), !!a.unsure, set(undefined, false, true))),
      a.allowed ? [end("low", "nolow", t(span ? "span_low" : "low"), t("nolow") + vast(type.min)), end("high", "nohigh", t(span ? "span_high" : "high"), t("nohigh") + vast(type.max)),
        h("div", { class: "leaf" }, h("span", { class: "name" }, t("gaps")), h("div", { class: "row" }, h("input", { type: "text", autocomplete: "off", "aria-label": t("gaps"), value: a.gaps || "", oninput: e => { a.gaps = e.target.value; save(); progress(); check(); } }), error))] : null];
  }
  const ask = [situation(q), h("h3", {}, t("ask")), verdict(a, redraw)];
  if (!a.allowed || a.unsure) return ask;
  if (q.kind === "choice") {
    a.right = a.right || {};
    return [ask, h("h3", {}, t("choice")), q.options.map((o, k) => h("div", { class: "option" }, h("strong", {}, `${t("option")} ${k + 1}`),
      h("dl", { class: "values" }, parts(q).map(p => { const v = at(p.path[0] === "result" ? o : o.mut, p.path); return [h("dt", {}, p.path.length > 1 ? `${p.group} ${label(p.w, p.path[p.path.length - 1])}` : p.group), h("dd", {}, show(v, p.type, p.w), p.before !== undefined && alike(p.before, v) ? h("span", { class: "hint" }, `  (${t("same")})`) : null)]; })),
      h("div", { class: "row" }, choose(t("right"), a.right[k] === true, () => { a.right[k] = true; redraw(); }), choose(t("wrong"), a.right[k] === false, () => { a.right[k] = false; redraw(); }))))];
  }
  if (!parts(q).length) return ask;
  return [ask, a.vague ? null : outcomeForm(q, a, redraw), h("p", {}, h("label", { class: "soft" }, box(!!a.vague, v => { a.vague = v; redraw(); }), " " + t("vague")))];
}

// ----- several situations side by side -----
const scalars = (type, path) => type.t === "struct" ? type.fields.flatMap(([n, ft]) => scalars(ft, [...path, n])) : [{ path, type }];
const inputsOf = q => D.functions[q.function].params.flatMap(([n, type]) => scalars(type, [n]));
/** Plain inputs and a short result: easy to compare row by row. */
function plain(q) {
  const f = D.functions[q.function];
  return q.kind === "case" && !!f.result && !f.mutable.length && scalars(f.result, []).length <= 3 && [...inputsOf(q), ...scalars(f.result, [])].every(s => s.type.t !== "array" && s.type.t !== "map");
}
/** "Which values are possible at all?" shows no situation. Several of these fit on one page, because none of them gives away the answer to another. */
const free = q => q.kind === "span" && !Object.keys(q.inputs).length;
/** What is shown at a time: the number of one question, or of all rows of a table, or of all questions without a situation. */
const STEPS = [];
{
  const tables = {}, lists = {}, count = q => D.questions.filter(o => o.function === q.function && plain(o)).length;
  D.questions.forEach((q, i) => {
    const list = `${q.function} ${q.result}`;
    if (free(q)) { if (lists[list]) lists[list].push(i); else STEPS.push(lists[list] = [i]); }
    else if (!plain(q) || count(q) < 3) STEPS.push([i]);
    else if (tables[q.function]) tables[q.function].push(i);
    else STEPS.push(tables[q.function] = [i]);
  });
}
function table(rows, redraw) {
  const qs = rows.map(i => D.questions[i]), leaves = inputsOf(qs[0]), differs = p => new Set(qs.map(q => String(at(q.inputs, p.path)))).size > 1;
  const varied = leaves.filter(differs), fixed = leaves.filter(p => !differs(p)), results = parts(qs[0]), value = (q, p) => show(at(q.inputs, p.path), p.type, limitWords(q, p.path)[0]);
  const order = rows.map((_, k) => k).sort((a, b) => { for (const p of varied) { const [x, y] = [a, b].map(k => at(qs[k].inputs, p.path)); if (x !== y) return p.type.t === "bool" ? (x ? 1 : -1) : p.type.t === "enum" ? p.type.variants.indexOf(x) - p.type.variants.indexOf(y) : BigInt(x) < BigInt(y) ? -1 : 1; } return 0; });
  const name = p => p.path.length > 1 ? label(p.w, p.path[p.path.length - 1]) : label(p.w, t("result"));
  return [h("h3", {}, t("table")), h("p", { class: "soft" }, t("tablenote")),
    fixed.length ? [h("p", { class: "soft" }, t("constant")), h("dl", { class: "values" }, fixed.map(p => [h("dt", {}, limitWords(qs[0], p.path)[1]), h("dd", {}, value(qs[0], p))]))] : null,
    h("div", { class: "wide" }, h("table", {}, h("thead", {}, h("tr", {}, varied.map(p => h("th", { scope: "col" }, limitWords(qs[0], p.path)[1])), results.map(p => h("th", { scope: "col", class: "answer" }, name(p))), h("th", {}))),
      h("tbody", {}, order.map(k => {
        const q = qs[k], a = answerOf(rows[k]), off = a.unsure || a.allowed === false || a.vague;
        a.parts = a.parts || {};
        const set = change => () => { Object.assign(a, change); redraw(); }, filled = () => results.some(p => a.parts[p.path.join(".")].value) ? true : undefined;
        return h("tr", {}, varied.map(p => h("td", {}, value(q, p))), results.map(p => {
          const id = p.path.join("."), s = a.parts[id] || (a.parts[id] = { value: null, open: false });
          return h("td", { class: "answer" }, off || s.open ? "–" : editor(s.value, p.type, p.w, v => { s.value = v; a.allowed = true; save(); progress(); }, redraw, name(p)));
        }), h("td", {}, h("div", { class: "row tight" }, choose(t("invalid"), a.allowed === false && !a.unsure, set(a.allowed === false && !a.unsure ? { allowed: filled() } : { allowed: false, unsure: false })),
          choose(t("doubt"), !!a.unsure, set(a.unsure ? { unsure: false, allowed: filled() } : { unsure: true, allowed: undefined })), h("button", { type: "button", onclick: () => { state.alone = rows[k]; redraw(); } }, t("alone")))));
      }))))];
}

// ----- pages -----
const main = document.getElementById("main");
function progress() {
  const done = STEPS.filter(rows => rows.every(complete)).length, all = STEPS.length;
  document.getElementById("bar").style.width = `${100 * done / all}%`;
  document.getElementById("count").textContent = `${done} / ${all}`;
  document.getElementById("title").textContent = D.title;
  document.getElementById("lang").textContent = t("lang");
  document.documentElement.lang = state.lang === "zh" ? "zh-Hant" : "en";
  document.querySelector(".bar").setAttribute("aria-valuenow", String(done));
  return all - done;
}
function go(i) { state.at = i; state.alone = null; save(); draw(); scrollTo(0, 0); const f = main.querySelector("h1,h2"); if (f) { f.tabIndex = -1; f.focus({ preventScroll: true }); } }
function draw() {
  progress();
  main.replaceChildren(...[state.at < 0 ? start() : state.at >= STEPS.length ? finish() : step(state.at)].flat(9).filter(Boolean));
}
function start() {
  const button = h("button", { class: "main", type: "button", disabled: !state.name.trim(), onclick: () => go(0) }, Object.keys(state.answers).length ? t("resume") : t("start"));
  return [h("h1", {}, t("heading")), h("div", { class: "card" }, t("intro").map(p => h("p", {}, p)), D.again ? h("p", { class: "notice" }, t("again")) : null),
    h("div", { class: "card" }, h("label", {}, t("name"), h("input", { type: "text", value: state.name, disabled: D.reviewer !== "", oninput: e => { state.name = e.target.value; button.disabled = !state.name.trim(); save(); } })), h("p", {}, button), h("p", { class: "soft" }, t("local")))];
}
function step(k) {
  const rows = STEPS[k], alone = rows.length > 1 && rows.includes(state.alone), i = alone ? state.alone : rows[0];
  const q = D.questions[i], a = answerOf(i), w = words(D.words.functions, q.function);
  const redraw = () => { save(); const y = scrollY; draw(); scrollTo(0, y); };
  const card = [h("p", { class: "soft" }, `${k + 1} / ${STEPS.length}`), h("h2", {}, label(w, q.function)), w.text ? h("p", { class: "soft" }, w.text) : null];
  return [rows.length > 1 && free(q) ? h("div", { class: "card" }, card, rows.map((r, n) => h("section", { class: "part" }, body(D.questions[r], answerOf(r), redraw, !n))))
    : rows.length > 1 && !alone ? h("div", { class: "card broad" }, card, table(rows, redraw))
    : h("div", { class: "card" }, card, body(q, a, redraw), h("h3", {}, t("note")), h("textarea", { rows: 2, "aria-label": t("note"), value: a.note || "", oninput: e => { a.note = e.target.value; save(); } }),
      alone ? h("p", {}, h("button", { type: "button", class: "main", onclick: () => { state.alone = null; redraw(); } }, t("back_table"))) : null),
    h("nav", {}, h("button", { type: "button", onclick: () => go(k - 1) }, t("back")), h("button", { type: "button", onclick: () => go(STEPS.length) }, t("overview")),
      h("button", { type: "button", class: "main", onclick: () => go(k + 1) }, t("next")))];
}
function finish() {
  const left = progress(), message = h("p", { role: "status" }), file = h("input", { type: "file", accept: ".pem,.key", style: "display:none", onchange: async e => { const f = e.target.files[0]; if (f) await exportFile(await f.text(), message); } });
  return [h("h1", {}, t("finish")), h("div", { class: "card" }, h("p", { class: left ? "notice" : "" }, left ? t("left")(left) : t("all")),
    h("div", { class: "row" }, h("button", { type: "button", class: "main", disabled: left > 0, onclick: () => exportFile(null, message) }, t("export")), h("button", { type: "button", disabled: left > 0, onclick: () => file.click() }, t("sign")), h("button", { type: "button", onclick: () => makeKey(message) }, t("make")), file),
    h("p", { class: "soft" }, t("signing")), message),
    h("div", { class: "card list" }, h("h2", {}, t("overview")), STEPS.map((rows, k) => { const f = D.questions[rows[0]].function, done = rows.every(complete); return h("button", { type: "button", onclick: () => go(k) }, h("span", {}, `${k + 1}. ${label(words(D.words.functions, f), f)}`), h("span", { class: done ? "done" : "error" }, done ? t("answered") : t("open"))); })),
    h("nav", {}, h("button", { type: "button", onclick: () => go(STEPS.length - 1) }, t("back")), restart())];
}
function restart() { let armed = false; return h("button", { type: "button", onclick: e => { if (!armed) { armed = true; e.target.textContent = t("sure"); return; } state.answers = {}; go(-1); } }, t("restart")); }

// ----- export -----
/** JSON text in which whole numbers of any size stay exact. Numbers are strings of digits until here. */
function write(value, type) {
  if (type.t === "bool") return String(value);
  if (type.t === "int") return String(BigInt(value));
  if (type.t === "enum") return JSON.stringify(value);
  if (type.t === "map") return `{${value.map(([k, v]) => `${JSON.stringify(type.key.t === "int" ? String(BigInt(k)) : String(k))}:${write(v, type.of)}`).join(",")}}`;
  if (type.t === "array") return `[${value.map(v => write(v, type.of)).join(",")}]`;
  return `{${type.fields.map(([n, ft]) => `${JSON.stringify(n)}:${write(value[n], ft)}`).join(",")}}`;
}
function filler(type) { return type.t === "bool" ? false : type.t === "int" ? "0" : type.t === "enum" ? type.variants[0] : type.t === "array" || type.t === "map" ? [] : null; }
function answerText(q, a) {
  if (a.unsure) return '{"unsure":true}';
  if ((q.kind === "span" || q.kind === "limit") && a.complex) return '{"other":true}';
  if (q.kind === "reach" || q.kind === "span" && q.values) return `{"values":[${q.values.filter(v => a.codes[v]).map(v => isInt(v) ? v : JSON.stringify(v)).join(",")}]}`;
  if (q.kind === "matters") {
    const [matters, limited] = ["result", "valid"].map(k => JSON.stringify(q.paths.filter(p => a.matters[p.join(".")] === k)));
    return `{"matters":${matters},"limited":${limited}}`;
  }
  if (q.kind === "changes") return `{"changes":${JSON.stringify(q.paths.filter(p => a.moves[p.join(".")] === "yes"))}}`;
  if (q.kind === "decides") return `{"decides":${JSON.stringify(q.paths.filter(p => a.answers[p.join(".")] === "yes"))}}`;
  if (q.kind === "compared") return `{"compared":${JSON.stringify(q.paths.filter(p => a.links[p.join(".")] === "others"))}}`;
  if (!a.allowed) return '{"allowed":false}';
  if (q.kind === "limit" || q.kind === "span") return `{"allowed":true,"low":${a.nolow ? "null" : BigInt(a.low)},"high":${a.nohigh ? "null" : BigInt(a.high)},"gaps":[${gapsOf(a).map(BigInt).join(",")}]}`;
  if (q.kind === "choice") return `{"allowed":true,"right":[${q.options.map((_, k) => k).filter(k => a.right[k]).join(",")}]}`;
  const f = D.functions[q.function], ps = parts(q), open = [];
  if (a.vague || !ps.length && !f.result && !f.mutable.length) return '{"allowed":true}';
  const build = (path, type) => {
    if (type.t === "struct") return Object.fromEntries(type.fields.map(([n, ft]) => [n, build([...path, n], ft)]));
    const s = a.parts[path.join(".")];
    if (s.open) { open.push(path); return problem(s.value, type) ? filler(type) : s.value; }
    return s.value;
  };
  const text = [];
  if (f.result) text.push(`"result":${write(build(["result"], f.result), f.result)}`);
  const mut = f.params.filter(([n]) => f.mutable.includes(n)).map(([n, type]) => `${JSON.stringify(n)}:${write(build([n], type), type)}`);
  if (mut.length) text.push(`"mut":{${mut.join(",")}}`);
  return `{"allowed":true,"outcome":{${text.join(",")}},"open":${JSON.stringify(open)}}`;
}
function payload() {
  const entries = D.questions.map(q => { const a = state.answers[q.id], note = (a.note || "").trim(); return `{"question":${q.raw},"answer":${answerText(q, a)}${note ? `,"note":${JSON.stringify(note)}` : ""}}`; });
  const now = new Date(), date = new Date(now - now.getTimezoneOffset() * 60000).toISOString().slice(0, 10);
  return `{"schema_version":"zeta-review-session-v0.3","reviewer":${JSON.stringify(state.name.trim())},"date":"${date}","contract_sha256":"${D.contract_sha256}","words_sha256":${JSON.stringify(D.words_sha256)},"follows":${JSON.stringify(D.follows)},"answers":[${entries.join(",")}]}`;
}
const hex = bytes => [...new Uint8Array(bytes)].map(b => b.toString(16).padStart(2, "0")).join("");
function download(name, text) { const url = URL.createObjectURL(new Blob([text], { type: "application/octet-stream" })); const a = h("a", { href: url, download: name }); document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(url), 10000); }
const publicHex = async key => { const x = (await crypto.subtle.exportKey("jwk", key)).x; return hex(Uint8Array.from(atob(x.replaceAll("-", "+").replaceAll("_", "/")), c => c.charCodeAt(0))); };
async function signed(text, pem) {
  const der = Uint8Array.from(atob(pem.replace(/-----[^-]+-----/g, "").replace(/\s/g, "")), c => c.charCodeAt(0));
  const key = await crypto.subtle.importKey("pkcs8", der, { name: "Ed25519" }, true, ["sign"]);
  const signature = await crypto.subtle.sign({ name: "Ed25519" }, key, new TextEncoder().encode("zeta-review-v0.3\n" + text));
  return { payload: text, key: await publicHex(key), signature: hex(signature) };
}
async function exportFile(pem, message) {
  const text = payload();
  let session = { payload: text };
  if (pem !== null) {
    try { session = await signed(text, pem); } catch (e) { message.textContent = e.name === "NotSupportedError" || !globalThis.crypto || !crypto.subtle ? t("nokey") : t("badkey"); return; }
  }
  const slug = state.name.trim().replace(/[^\p{L}\p{N}]+/gu, "-");
  download(`${D.file}.${slug}.zeta.review.json`, JSON.stringify({ schema_version: "zeta-review-v0.3", sessions: [...D.sessions, session] }, null, 2) + "\n");
  message.textContent = t("saved");
}
async function makeKey(message) {
  try {
    const pair = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
    const der = new Uint8Array(await crypto.subtle.exportKey("pkcs8", pair.privateKey));
    download(`${(state.name.trim() || "reviewer").replace(/[^\p{L}\p{N}]+/gu, "-")}.pem`, `-----BEGIN PRIVATE KEY-----\n${btoa(String.fromCharCode(...der)).replace(/(.{64})/g, "$1\n")}\n-----END PRIVATE KEY-----\n`);
    message.replaceChildren(t("keynote"), h("br"), h("code", {}, await publicHex(pair.privateKey)));
  } catch (_) { message.textContent = t("nokey"); }
}
document.getElementById("lang").addEventListener("click", () => { state.lang = state.lang === "zh" ? "en" : "zh"; save(); draw(); });
draw();
