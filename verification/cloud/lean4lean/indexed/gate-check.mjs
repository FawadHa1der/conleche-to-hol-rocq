// Independent postorder scan. --emit writes a finite test of the
// executable in Rocq. The checker calls there use no cost theorems.
import assert from 'node:assert/strict'

function visit(a, mask, f, cursor = {pos: 0}) {
  if (typeof a === 'boolean') return 1
  const here = cursor.pos++
  const first = visit(a.l, mask, f, cursor)
  if (first !== 1) return first
  const second = visit(a.r, mask, f, cursor)
  if (second !== 1) return second
  if (f < 9 || f < a.k + 5) return 0
  return (mask >> here & 1) ? 2 : 1
}
function run(a, f) {
  while (typeof a !== 'boolean') {
    if (f < 3 + a.j) return undefined
    f -= 2
    a = a.b ? a.l : a.r
  }
  return f >= 1 ? a : undefined
}
const fork = (k, j, b, l, r) => ({k, j, b, l, r})
const comb = n => n ? fork(n + 4, 0, true, true, comb(n-1)) : false
let cases = 0, distinct = 0
for (let n = 1; n <= 12; n++) {
  const seen = new Set(), tree = comb(n)
  for (let mask = 0; mask < 2 ** n; mask++) {
    const depth = mask ? Math.floor(Math.log2(mask)) : 0
    let trace = ''
    for (let f = 0; f <= 10 + n; f++) {
      cases++
      const status = visit(tree, mask, f)
      trace += status
      assert.equal(status, f < 9 + n - depth ? 0 : mask ? 2 : 1)
      assert.equal(run(tree, f), f >= 3 ? true : undefined)
    }
    seen.add(trace)
  }
  assert.equal(seen.size, n + 1)
  distinct += seen.size
}

function print(a) {
  return typeof a === 'boolean' ? `(returner ${a})` :
    `(fork ${a.k} ${a.j} ${a.b} ${print(a.l)} ${print(a.r)})`
}
const rows = []
function add(a, m, fs) {
  const flags = Array.from({length: 4}, (_, i) => Boolean(m >> i & 1))
  for (const f of fs) {
    const status = visit(a, m, f)
    const out = run(a, f)
    const wh = out === undefined ? 0 : out ? 1 : 2
    rows.push(`  trial ${print(a)} [${flags.join(';')}] ${f} = (${wh},${f >= 5 ? 1 : 0},${status},${status},${status})`)
  }
}
for (const b of [true, false]) for (const m of [0, 1]) {
  add(fork(0, 0, b, true, false), m, [2, 3, 4, 5, 8, 9])
  add(fork(8, 14, b, true, false), m, [12, 13, 16, 17])
}
for (let m = 0; m < 8; m++)
  add(comb(3), m, [9, 10, 11, 12])
const tree = fork(12, 2, false, fork(2, 4, false, false, true), fork(9, 3, true, false, true))
for (const m of [0, 1, 2, 4, 6]) add(tree, m, [8, 9, 13, 14, 16, 17])
if (process.argv.includes('--emit')) {
  console.log(`From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import BodyChecks ExecutableIota SyncChoice GatesMask.
Import ListNotations.
Definition code {A} (x:Syntax.result A) :=
  match x with
  | Accept _ => 1 | Decline OutOfFuel => 0 | Reject TypeMismatch => 2 | _ => 9
  end.
Definition trial a bits f :=
  let x := program (fun i => nth i bits false) 0 a in
  (match whnf f ds [] empty_context x with
   | Accept y => if expr_eqb y (output true) then 1 else if expr_eqb y (output false) then 2 else 9
   | Decline OutOfFuel => 0 | _ => 9 end,
   match defeq f ds [] empty_context x (output false) with
   | Accept true => 1 | Decline OutOfFuel => 0 | _ => 9 end,
   code (infer f ds [] empty_context x),
   code (check_defeq f ds [] empty_context x (output false)),
   code (admit f ds (InputTheorem fresh [] truth x))).
`)
  for (const row of rows) console.log(`Goal ${row.trim()}. Proof. vm_compute. reflexivity. Qed.`)
} else {
  const stats = {cases, distinct, controls: rows.length}
  if (process.argv.includes('--check'))
    assert.deepEqual(stats, {cases: 180204, distinct: 90, controls: 102})
  console.log(stats)
}
