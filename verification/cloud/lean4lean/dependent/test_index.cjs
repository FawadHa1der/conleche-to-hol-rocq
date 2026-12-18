// Test the self-contained index's control handlers without browser dependencies.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const html = fs.readFileSync(path.join(__dirname, "index.html"), "utf8");
const source = html.split("<script>")[1].split("</script>")[0];
function makeNode() {
  return {
    value: "", children: [], append(x) { this.children.push(x); },
    replaceChildren(...xs) { this.children = xs; },
    insertCell() { const cell = makeNode(); this.append(cell); return cell; },
    scrollIntoView() {}
  };
}
const ids = Object.fromEntries([...html.matchAll(/ id="(\w+)"/g)].map(m => [m[1], makeNode()]));
const context = vm.createContext({
  document: {getElementById(id) {return ids[id];}, createElement: makeNode},
  setTimeout: f => f()
});
vm.runInContext(source, context);
assert.equal(ids.prev.disabled, true);
assert.equal(ids.count.textContent, "1–40 of 1158 queries");
for (const [audit, expected] of [["",1158], ["injectivity",262], ["observers",1116],
                                  ["collapse",358], ["spectrum",367]]) {
  ids.audit.value = audit;
  ids.audit.onchange();
  const seen = new Set();
  do {
    for (const row of ids.rows.children) {
      const a = row.children[0].children[0];
      assert.match(a.href, /^https:\/\/github\.com\/FawadHa1der\/conleche-to-hol-rocq\/blob\/[a-f0-9]{40}\//);
      const match = a.href.match(/\/(verification\/cloud\/lean4lean\/[\w/]+\.v)#L([0-9]+)$/);
      assert.ok(match);
      const line = fs.readFileSync(path.resolve(__dirname, "../../../..", match[1]), "utf8")
        .split("\n")[Number(match[2])-1];
      const name = a.textContent.split(".").pop();
      assert.ok(line.includes(name === "Good_ind" ? "Inductive Good" : name), a.textContent);
      assert.ok(!seen.has(a.textContent));
      seen.add(a.textContent);
      assert.ok(row.children[1].textContent.includes(audit));
    }
    if (ids.next.disabled) break;
    ids.next.onclick();
  } while (seen.size <= expected);
  assert.equal(seen.size, expected);
  ids.prev.onclick();
  assert.equal(ids.next.disabled, false);
}
ids.q.value = "SPECTRUM first_Positive";
ids.q.oninput();
assert.equal(ids.rows.children.length, 1);
ids.q.value = "no-such-lemma";
ids.q.oninput();
assert.equal(ids.rows.children.length, 0);
assert.ok(ids.next.disabled && ids.prev.disabled);
ids.q.value = ids.audit.value = "";
ids.controls.onreset();
assert.equal(ids.count.textContent, "1–40 of 1158 queries");
console.log("Verified all 1,158 source anchors and all four audit filters, pagination, search and reset.");
