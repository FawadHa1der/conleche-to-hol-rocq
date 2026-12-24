// Independent numerical model of identification and public sort equality.
// --emit produces small direct tests against LeanPort's checker.
import assert from 'node:assert/strict'

let seed = 0x170da17
const pick = k => (seed = (Math.imul(1664525, seed) + 1013904223) >>> 0) % k
const range = n => Array.from({length: n}, (_, i) => i)
const Z = ['z']
const P = i => ['p', i]
const S = a => ['s', a]
const M = (a, b) => ['m', a, b]
const I = (a, b) => ['i', a, b]
const equal = (x, y) => JSON.stringify(x) === JSON.stringify(y)

function generate(d, depth) {
  if (!depth || !pick(5)) return d && pick(4) ? P(pick(d)) : Z
  const sub = () => generate(d, depth - 1)
  return pick(3) ? [pick(3) ? 'i' : 'm', sub(), sub()] : S(sub())
}

function at([tag, a, b], xs) {
  switch (tag) {
    case 'z': return 0
    case 'p': return xs[a] ?? 0
    case 's': return at(a, xs) + 1
    case 'm': return Math.max(at(a, xs), at(b, xs))
    case 'i': {
      const y = at(b, xs)
      return y === 0 ? 0 : Math.max(at(a, xs), y)
    }
  }
  throw new Error('unknown constructor')
}

// Measure recursion directly. In an imax the right argument sets
// the pattern of recursive calls, including discarded left branches.
function cost([tag, a, b]) {
  if (tag === 'z' || tag === 'p') return 1
  if (tag === 's') return 1 + cost(a)
  if (tag === 'm') return 1 + Math.max(cost(a), cost(b))
  const [op, x, y] = b
  switch (op) {
    case 'z': return 1
    case 'p': return 1 + cost(a)
    case 's': return 1 + Math.max(cost(a), cost(x))
    case 'm': return 1 + Math.max(cost(I(a, x)), cost(I(a, y)))
    case 'i': return 1 + Math.max(cost(I(a, y)), cost(b))
  }
}

function support(xs) {
  return xs.reduce((mask, x, i) => x ? mask + 2 ** i : mask, 0)
}
function learn(d, query) {
  const questions = []
  const ask = xs => { questions.push(xs); return query(xs) }
  const full = 2 ** d - 1
  const c = ask(range(d).map(() => 1))
  const rows = range(full + 1).map(mask => {
    const s = range(d).map(i => (mask >> i) & 1)
    const low = mask === full ? c : ask(s)
    const charges = s.map((enabled, i) => enabled ?
      Math.max(0, ask(s.with(i, c + 1)) - c) : 0)
    return xs => charges.reduce((y, k, i) => k ? Math.max(y, xs[i] + k - 1) : y, low)
  })
  assert.equal(questions.length, 2 ** d + d * 2 ** (d - 1))
  assert.ok(questions.flat().every(x => x <= c + 1))
  return {questions, read: xs => rows[support(xs)](xs)}
}

function show([tag, a, b]) {
  if (tag === 'z') return 'LZero'
  if (tag === 'p') return '(LParam (NameNum NameAnon ' + a + '%N))'
  if (tag === 's') return '(LSucc ' + show(a) + ')'
  return '(' + (tag === 'i' ? 'LIMax' : 'LMax') + ' ' + show(a) + ' ' + show(b) + ')'
}

const emit = process.argv.includes('--emit')
if (emit) console.log(`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Universes Checker.
Import ListNotations.
Definition ps := [NameNum NameAnon 0%N; NameNum NameAnon 1%N;
                  NameNum NameAnon 2%N; NameNum NameAnon 3%N].`)
const stats = {pairs: 0, samples: 0, identical: 0, converted: 0, unequal: 0, controls: 0}
function check(d, a, b, direct) {
  stats.pairs++
  const model = learn(d, xs => at(a, xs))
  // A public reference determines the entire comparison batch.
  const agree = model.questions.every(xs => at(a, xs) === at(b, xs))
  const same = equal(a, b)
  stats[same ? 'identical' : agree ? 'converted' : 'unequal']++
  const limit = 1 + Math.max(cost(a), cost(b))
  function probe(xs) {
    stats.samples++
    assert.equal(model.read(xs), at(a, xs))
    if (agree) assert.equal(at(a, xs), at(b, xs))
  }
  const grid = xs => xs.length === d ? probe(xs) :
    [0, 1, 2, 4, 7].forEach(x => grid(xs.concat(x)))
  grid([])
  for (let i = 0; i < 20; i++) probe(range(d).map(() => pick(1024)))
  if (!direct) return
  const n = stats.pairs
  const raw = same ? 1 : limit, checked = same ? 1 : limit + 1
  if (emit) console.log('Definition a' + n + ' := ' + show(a) +
    '.\nDefinition b' + n + ' := ' + show(b) + '.')
  for (const [op, fuel, result] of [
    ['level_equiv', limit - 1, 'Accept ' + agree],
    ['defeq', raw, 'Accept ' + agree],
    ['check_defeq', checked, agree ? 'Accept tt' : 'Reject TypeMismatch']
  ]) {
    for (const f of [fuel - 1, fuel, fuel + 4]) {
      const args = op === 'level_equiv' ? ' a' + n + ' b' + n :
        ' [] ps empty_context (ESort a' + n + ') (ESort b' + n + ')'
      const want = f < fuel ? 'Decline OutOfFuel' : result
      stats.controls++
      if (emit) console.log('Goal ' + op + ' ' + f + args + ' = ' + want +
        '. Proof. vm_compute. reflexivity. Qed.')
    }
  }
}
for (let d = 0; d <= 4; d++) {
  for (let i = 0; i < 128; i++) {
    const a = generate(d, 4)
    const b = [() => a, () => M(a, Z), () => I(a, Z), () => generate(d, 4),
      () => S(a), () => M(a, a)][i % 6]()
    check(d, a, b, i < 8)
  }
}
assert.equal(cost(I(S(S(S(P(0)))), Z)), 1)
if (!emit) console.log(JSON.stringify(stats))
